/* tile.c: finds the biomes of a tile of 64 x 64 cells without calculating every noise at every cell.

   Everything here works with ranges. For a climate value of a cell or of a whole block of 8 x 8 cells there is a lowest
   and a highest number that the value in cubiomes (times 10000, before it is rounded towards 0) is certain to be in. If
   all of that is in one biome then so is the cell, and if not the range is made smaller with more work:

   1. A polynomial for each block takes the place of the coarse octaves of a climate value, and the most that the others
      can add up to is added to the range. This gives a range for a whole block (find_range), and then for its cells
   2. The other octaves at the cells, for continentalness one pair after the other
   3. The same with a polynomial for only the coarsest octaves
   4. All octaves at the cells, in single precision
   5. The value from cubiomes, for the few cells that are still too close to an edge
   6. For caves, where several values count at once, what cubiomes says about the whole cell

   So the result is always what cubiomes would say, the steps only decide how soon it is known. This rests on:

   - the most a noise can be, for the octaves that are left out: PERLIN_MAX and World.rest in fast.c
   - how far a polynomial can be from its octaves: OFF
   - the rounding in all of these: world_init in fast.c
   - the edges of the biomes, for numbers that are not rounded towards 0 yet: the end of plan_init in fast.c
   - the comparison of the distances to two biomes: contest, and Pair in tile.h
   - the range of the terrain: knots_range, curve_range, find_depth
   - no caves in the air: target_init in fast.c

   check.c calculates the numbers in these again and compares all ranges with cubiomes. This file can be compiled with
   fused multiply-adds, they only round less. The rest needs -ffp-contract=off to get the same numbers as the game */
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include "tile.h"

/* gcc on Windows can't align the stack for 32 byte vectors, the Makefile sets UNALIGNED_MOVES if the assembler can work
   around that */
#if defined(__AVX2__) && (!defined(_WIN32) || defined(UNALIGNED_MOVES))
#define VL 8
#else
#define VL 4
#endif
#ifdef __SSE2__
#include <immintrin.h>
#endif

typedef float vf __attribute__((vector_size(VL * 4), may_alias));
typedef int32_t vi __attribute__((vector_size(VL * 4), may_alias));

#define VN (TAREA / VL)     /* vectors in a tile */
#define VROW (TILE / VL)    /* vectors in a row of it */
#define BL 8                /* cells across a block */
#define NB (TILE / BL)      /* blocks across a tile */
#define BV (BL / VL)        /* vectors across a block */
#define BLOCK(i) ((i) / (VROW * BL) * NB + (i) % VROW / BV)     /* the block that vector i is in */
#define LANES ((1u << VL) - 1)
#define HB (NB / 2)         /* blocks across a quarter of the tile, the part that is started at once */
#define QUARTER(q) (0x0f0f0f0fULL << ((q) % 2 * HB + (q) / 2 * HB * NB))
#define PAIRS 6             /* octaves of the shift noise */

#define SPLAT(x) ((x) - (vf){0})
#define NONE 255            /* the state of a cell that is not known yet */

/* for the results of comparisons: is any lane true, and a bit per lane */
static inline int any(vi m)
{
#if VL == 8
    return !_mm256_testz_si256((__m256i)m, (__m256i)m);
#elif defined(__SSE2__)
    return _mm_movemask_epi8((__m128i)m) != 0;
#else
    int32_t r = 0;
    for (int i = 0; i < VL; i++) r |= m[i];
    return r != 0;
#endif
}

static inline unsigned bits(vi m)
{
#if VL == 8
    return _mm256_movemask_ps((__m256)m);
#elif defined(__SSE2__)
    return _mm_movemask_ps((__m128)m);
#else
    unsigned r = 0;
    for (int i = 0; i < VL; i++) r |= (unsigned)(m[i] & 1) << i;
    return r;
#endif
}

static inline vf blend(vi m, vf a, vf b) { return (vf)((m & (vi)a) | (~m & (vi)b)); }
static inline vi choose(vi m, vi a, vi b) { return (m & a) | (~m & b); }
#if VL == 8
static inline vf vmax(vf a, vf b) { return (vf)_mm256_max_ps((__m256)a, (__m256)b); }
static inline vf vmin(vf a, vf b) { return (vf)_mm256_min_ps((__m256)a, (__m256)b); }
#elif defined(__SSE2__)
static inline vf vmax(vf a, vf b) { return (vf)_mm_max_ps((__m128)a, (__m128)b); }
static inline vf vmin(vf a, vf b) { return (vf)_mm_min_ps((__m128)a, (__m128)b); }
#else
static inline vf vmax(vf a, vf b) { return blend(a > b, a, b); }
static inline vf vmin(vf a, vf b) { return blend(a < b, a, b); }
#endif
static inline vf vabs(vf a) { return (vf)((vi)a & 0x7fffffff); }
static inline vf whole(vf a) { return __builtin_convertvector(__builtin_convertvector(a, vi), vf); }
/* t^3 (6 t^2 - 15 t + 10) from the middle on, that is never off by more than 2 in 2^-24. The way the game does it that is 19 */
#define FADE(t) (((t) - 0.5f) * (((t) - 0.5f) * ((t) - 0.5f) * (((t) - 0.5f) * ((t) - 0.5f) * 6.0f - 5.0f) + 1.875f) + 0.5f)
#define FADE_OFF 1.9
static inline vf fade(vf t) { return FADE(t); }
static inline vf vlerp(vf t, vf a, vf b) { return a + t * (b - a); }

/* over all lanes */
static inline float lowest(vf v)
{
#if VL == 8
    __m128 a = _mm_min_ps(_mm256_castps256_ps128((__m256)v), _mm256_extractf128_ps((__m256)v, 1));
#elif defined(__SSE2__)
    __m128 a = (__m128)v;
#endif
#ifdef __SSE2__
    a = _mm_min_ps(a, _mm_movehl_ps(a, a));
    return _mm_cvtss_f32(_mm_min_ss(a, _mm_shuffle_ps(a, a, 1)));
#else
    float r = v[0];
    for (int i = 1; i < VL; i++) r = v[i] < r ? v[i] : r;
    return r;
#endif
}
static inline float highest(vf v) { return -lowest(-v); }

/* the planes of the lattice points ix, turned from one per point into one vector per coefficient */
static inline void get_planes(const float (*n)[4], const int32_t *ix, vf g[3])
{
#if VL == 8
#define PAIR(i) _mm256_insertf128_ps(_mm256_castps128_ps256(_mm_load_ps(n[ix[i]])), _mm_load_ps(n[ix[i + 4]]), 1)
    __m256 r0 = PAIR(0), r1 = PAIR(1), r2 = PAIR(2), r3 = PAIR(3);
#undef PAIR
    __m256 a = _mm256_unpacklo_ps(r0, r1), b = _mm256_unpackhi_ps(r0, r1);
    __m256 c = _mm256_unpacklo_ps(r2, r3), d = _mm256_unpackhi_ps(r2, r3);
    g[0] = (vf)_mm256_shuffle_ps(a, c, 0x44);
    g[1] = (vf)_mm256_shuffle_ps(a, c, 0xee);
    g[2] = (vf)_mm256_shuffle_ps(b, d, 0x44);
#elif defined(__SSE2__)
    __m128 r0 = _mm_load_ps(n[ix[0]]), r1 = _mm_load_ps(n[ix[1]]), r2 = _mm_load_ps(n[ix[2]]), r3 = _mm_load_ps(n[ix[3]]);
    __m128 a = _mm_unpacklo_ps(r0, r1), c = _mm_unpacklo_ps(r2, r3);
    g[0] = (vf)_mm_movelh_ps(a, c);
    g[1] = (vf)_mm_movehl_ps(c, a);
    g[2] = (vf)_mm_movelh_ps(_mm_unpackhi_ps(r0, r1), _mm_unpackhi_ps(r2, r3));
#else
    float t[3][VL];
    for (int i = 0; i < VL; i++)
        for (int k = 0; k < 3; k++) t[k][i] = n[ix[i]][k];
    memcpy(g, t, sizeof t);
#endif
}

/* a value is somewhere from lo to hi */
typedef struct { vf lo, hi; } Span;

/* (not (Span){lo, hi}: gcc 9 does not take vectors there) */
static inline Span span(vf lo, vf hi) { Span s; s.lo = lo; s.hi = hi; return s; }

#define FINE_IN 0x100        /* val has the octaves after the coarse ones */
#define ALL_IN 1             /* val has all octaves */
#define ALL AXES             /* polynomials number a only have the coarse octaves of a climate value, number a + ALL more of them */

/* the tile being worked on. step: cells between two pixels, if it is more than 1 the cells are not shifted */
typedef struct
{
    const World *w;
    const Target *g;
    int step, fitted;           /* fitted: a bit for every value that has its polynomials */
    const Fit *fit;
    double x0, z0;
    uint64_t begun, boxes;      /* the blocks that are started, and those that have their part of Scratch.box */
    uint64_t open, deep;        /* blocks that have to be looked at cell by cell, for their surface biome and for caves */
} Tile;

/* where the cells of the tile are on the lattices of the shift noise, along its lines and across them, and the factors
   that this gives for the lattice points on both sides */
typedef struct
{
    int32_t at[PAIRS][TILE], line[PAIRS][TILE];
    vi order[PAIRS][VROW];              /* at, for a vector, from its first one on */
    vf x[PAIRS][4][VROW];
    float weight[PAIRS][4][TILE];
} Lines;

struct Scratch
{
    Tile tile;
    Lines lines[2];                 /* for the shift in x and in z */
    vf su[VN], sv[VN];              /* how far the shift noise moves each cell, in cells */
    vf tu[VN], tv[VN];              /* where that is, from the middle of its block, in units of 4 cells */
    vf val[AXES][VN];               /* sums of octaves, got says of which */
    vf rough[VN];                   /* continentalness from the polynomials */
    vi state[VN];                   /* what the cells are, or NONE */
    vi idx[VN], amb[VN];            /* the combination of bands they are in, and the cells that only cubiomes can decide */
    float co[2 * AXES][NB][25][NB]; /* the blocks' polynomials [row of blocks][power of z * 5 + power of x][block] */
    float err[2 * AXES][NB * NB];   /* and how far they can be off from the value, or the coarse ones from their octaves */
    float ru[NB * NB], rv[NB * NB]; /* the most tu and tv are away from 0 in each block */
    float box[VN][4];               /* the lowest and highest tu and tv of a vector, for the blocks in Tile.boxes */
    Span range[AXES][NB * NB / VL];
    uint8_t lo[AXES][NB * NB], hi[AXES][NB * NB];       /* the bands the blocks can be in */
    uint8_t rivals[NB * NB][2];     /* the biomes that some block may lose to underground, and the same for the bridged cells */
    uint16_t got[VN];               /* bits for every climate value: FINE_IN << a and ALL_IN << a */
    short live[VN], some[VN], more[VN], new[VN];
    void *mem;
};

static Scratch *scratch_make(void)
{
    char *m = malloc(sizeof(Scratch) + 64);
    Scratch *s = (Scratch *)(((uintptr_t)m + 63) & ~(uintptr_t)63);
    s->mem = m;
    return s;
}

static void scratch_drop(Scratch *s) { free(s->mem); }

static inline int down(double x) { int i = (int)x; return i - (x < i); }

/* --------------------------------------------------------------------------------------------------------- the shift */

/* the lanes i of a, for every lane */
static inline vf pick(vf a, vi i)
{
#if VL == 8
    return (vf)_mm256_permutevar8x32_ps((__m256)a, (__m256i)i);
#else
    return (vf){a[i[0]], a[i[1]], a[i[2]], a[i[3]]};
#endif
}

static inline vf load_sum(const float *a, const float *b)
{
    vf x, y;
    memcpy(&x, a, sizeof x); memcpy(&y, b, sizeof y);
    return x + y;
}

/* splits n places x0 + i * f on the lattice into the points before them and the distances from those */
static inline __attribute__((always_inline)) void split(double x0, double f, int n, int32_t *at, float *d)
{
    for (int i = 0; i < n; i++)
    {
        double x = x0 + i * f;
        int32_t l = (int32_t)x;
        l -= x < l;
        at[i] = l;
        d[i] = (float)(x - l);
    }
}

/* the factors that a place in a lattice cell gives for the lattice points before and after it: for the constant of their
   planes and the slope to here */
static inline __attribute__((always_inline)) void factors(const float *d, int n, float *w0, float *w1, float *w2, float *w3)
{
    float t[TILE];
    for (int i = 0; i < n; i++) t[i] = FADE(d[i]);
    for (int i = 0; i < n; i++) w0[i] = 1.0f - t[i];
    for (int i = 0; i < n; i++) w1[i] = d[i] * (1.0f - t[i]);
    for (int i = 0; i < n; i++) w2[i] = t[i];
    for (int i = 0; i < n; i++) w3[i] = (d[i] - 1.0f) * t[i];
}

static void lines_init(Lines *l, const Shift *shift, double line0, double run0)
{
    for (int k = 0; k < PAIRS; k++)
    {
        const Shift *o = &shift[k];
        float d[2][TILE];
        split(run0 * o->f + o->run, o->f, TILE, l->at[k], d[0]);
        split(line0 * o->f + o->line, o->f, TILE, l->line[k], d[1]);
        for (int i = 0; i < VROW; i++) { memcpy(&l->order[k][i], l->at[k] + i * VL, sizeof(vi)); l->order[k][i] -= l->at[k][i * VL]; }
        factors(d[0], TILE, (float *)l->x[k][0], (float *)l->x[k][1], (float *)l->x[k][2], (float *)l->x[k][3]);
        factors(d[1], TILE, l->weight[k][0], l->weight[k][1], l->weight[k][2], l->weight[k][3]);
    }
}

/* The shift noise at every cell of a quarter of the tile, starting at line z0 and at x0 along the lines. val has a row for
   every place along the lines' direction. In a table all lattice points of a line follow each other */
static void add_shift(const Shift *shift, const Lines *lines, int z0, int x0, vf *val)
{
    enum { HALF = TILE / 2, MOST = HALF / 2 + 3, PART = 4 };    /* PART: vectors of a row at once, two registers for each */
    vf P[PAIRS][MOST][2][VROW / 2];             /* [octave][line][constant and slope across the lines] */
    for (int k = 0; k < PAIRS; k++)
    {
        const Shift *o = &shift[k];
        const int32_t *at = lines->at[k] + x0, first = lines->line[k][z0], last = lines->line[k][z0 + HALF - 1] + 1;
        const vf *x = lines->x[k][0] + x0 / VL;
        const vi *order = lines->order[k] + x0 / VL;
        for (int l = first; l <= last; l++)
        {
            vf *p = P[k][l - first][0], *r = P[k][l - first][1];
            const int g = o->at[0][l & 0xff], h = o->at[1][l & 0xff];
            for (int i = 0; i < VROW / 2; i++)
            {   /* a lattice cell is at least 1.96 cells long, so all lattice points for them are in one vector */
                const vi q = order[i], q1 = q + 1;
                const int u = (g + at[i * VL]) & 0xff, v = (h + at[i * VL]) & 0xff;
                const vf a = load_sum(o->t[0][0] + u, o->t[1][0] + v), b = load_sum(o->t[0][1] + u, o->t[1][1] + v), c = load_sum(o->t[0][2] + u, o->t[1][2] + v);
                p[i] = pick(c, q) * x[i] + pick(a, q) * x[VROW + i] + pick(c, q1) * x[2 * VROW + i] + pick(a, q1) * x[3 * VROW + i];
                r[i] = pick(b, q) * x[i] + pick(b, q1) * x[2 * VROW + i];
            }
        }
    }
    for (int j = z0; j < z0 + HALF; j++)
        for (int i0 = 0; i0 < VROW / 2; i0 += PART)
        {
            vf r[PART] = {{0}}, t[PART] = {{0}};
            for (int k = 0; k < PAIRS; k++)
            {
                const vf *p = P[k][lines->line[k][j] - lines->line[k][z0]][0] + i0;
                const vf w0 = SPLAT(lines->weight[k][0][j]), w1 = SPLAT(lines->weight[k][1][j]);
                const vf w2 = SPLAT(lines->weight[k][2][j]), w3 = SPLAT(lines->weight[k][3][j]);
#pragma GCC unroll 4
                for (int i = 0; i < PART; i++) { r[i] += p[i] * w0; t[i] += p[VROW / 2 + i] * w1; }
#pragma GCC unroll 4
                for (int i = 0; i < PART; i++) { r[i] += p[VROW + i] * w2; t[i] += p[VROW + VROW / 2 + i] * w3; }
            }
            for (int i = 0; i < PART; i++) val[j * VROW + x0 / VL + i0 + i] = r[i] + t[i];
        }
}

/* swaps the rows and the columns of a quarter of a tile, that starts at row z0 and column x0 of the result */
static void turn(const vf *from, vf *to, int z0, int x0)
{
    const float *f = (const float *)from;
    for (int j = z0; j < z0 + TILE / 2; j += VL)
        for (int i = x0 / VL; i < x0 / VL + VROW / 2; i++)
        {
#if VL == 8
            __m256 a[8], b[8];
            for (int k = 0; k < 4; k++)
            {
                a[k] = _mm256_insertf128_ps(_mm256_castps128_ps256(_mm_load_ps(f + (i * VL + k) * TILE + j)), _mm_load_ps(f + (i * VL + k + 4) * TILE + j), 1);
                a[k + 4] = _mm256_insertf128_ps(_mm256_castps128_ps256(_mm_load_ps(f + (i * VL + k) * TILE + j + 4)), _mm_load_ps(f + (i * VL + k + 4) * TILE + j + 4), 1);
            }
            for (int k = 0; k < 8; k += 4)
            {
                b[k] = _mm256_unpacklo_ps(a[k], a[k + 1]); b[k + 1] = _mm256_unpackhi_ps(a[k], a[k + 1]);
                b[k + 2] = _mm256_unpacklo_ps(a[k + 2], a[k + 3]); b[k + 3] = _mm256_unpackhi_ps(a[k + 2], a[k + 3]);
                to[(j + k) * VROW + i] = (vf)_mm256_shuffle_ps(b[k], b[k + 2], 0x44);
                to[(j + k + 1) * VROW + i] = (vf)_mm256_shuffle_ps(b[k], b[k + 2], 0xee);
                to[(j + k + 2) * VROW + i] = (vf)_mm256_shuffle_ps(b[k + 1], b[k + 3], 0x44);
                to[(j + k + 3) * VROW + i] = (vf)_mm256_shuffle_ps(b[k + 1], b[k + 3], 0xee);
            }
#else
            for (int k = 0; k < VL; k++)
                for (int l = 0; l < VL; l++) to[(j + k) * VROW + i][l] = f[(i * VL + l) * TILE + j + k];
#endif
        }
}

/* gets everything ready for a new tile */
static void set_up(Scratch *s, const World *w, const Target *g, int x0, int z0, int step)
{
    s->tile = (Tile){ .w = w, .g = g, .x0 = x0, .z0 = z0, .step = step, .fit = w->fit[step == 1 ? 0 : step == 4 ? 1 : 2] };
    if (step == 1)
    {
        lines_init(&s->lines[0], w->shx, x0, z0);
        lines_init(&s->lines[1], w->shz, z0, x0);
    }
    memset(s->got, 0, sizeof s->got);
    /* a vector of blocks can have some that aren't started yet, and find_depth needs numbers in all lanes */
    memset(s->ru, 0, sizeof s->ru);
    memset(s->rv, 0, sizeof s->rv);
}

/* finds out where the cells of a quarter of the tile are after the shift */
static void place(Scratch *s, int quarter)
{
    const Tile *t = &s->tile;
    const int x0 = quarter % 2 * (TILE / 2), z0 = quarter / 2 * (TILE / 2), i0 = x0 / VL;
    if (t->step == 1)
    {
        add_shift(t->w->shx, &s->lines[0], x0, z0, s->val[0]);
        add_shift(t->w->shz, &s->lines[1], z0, x0, s->sv);
        turn(s->val[0], s->su, z0, x0);
    }
    float col[BL] __attribute__((aligned(32)));
    vf c[BV];
    for (int i = 0; i < BL; i++) col[i] = i - 3.5f;
    memcpy(c, col, sizeof c);
    for (int bz = z0 / BL; bz < z0 / BL + HB; bz++)
    {
        vf u[VROW / 2], v[VROW / 2];
        for (int i = 0; i < VROW / 2; i++) u[i] = v[i] = (vf){0};
        for (int j = 0; j < BL; j++)
            for (int k = 0; k < VROW / 2; k++)
            {
                const int i = (bz * BL + j) * VROW + i0 + k;
                s->tu[i] = c[k % BV] * 0.25f; s->tv[i] = SPLAT((j - 3.5f) * 0.25f);
                if (t->step == 1) { s->tu[i] += s->su[i] * 0.25f; s->tv[i] += s->sv[i] * 0.25f; }
                u[k] = vmax(u[k], vabs(s->tu[i])); v[k] = vmax(v[k], vabs(s->tv[i]));
            }
        for (int b = 0; b < HB; b++)
        {
            vf x = u[b * BV], z = v[b * BV];
            for (int k = 1; k < BV; k++) { x = vmax(x, u[b * BV + k]); z = vmax(z, v[b * BV + k]); }
            s->ru[bz * NB + x0 / BL + b] = highest(x); s->rv[bz * NB + x0 / BL + b] = highest(z);
        }
    }
}

/* ------------------------------------------------------------------------------------------------------- the octaves */

/* adds an octave at every point of a regular grid, X and Z are the columns' and rows' positions */
static inline __attribute__((always_inline)) void add_grid(const Octave *o, const double *X, int nx, const double *Z, int nz, vf *val)
{
    int32_t s0[TILE] __attribute__((aligned(32))), s1[TILE] __attribute__((aligned(32))), at[2 * TILE], n = 0;
    float dxs[TILE] __attribute__((aligned(32)));
    vf dx[VROW], sx[VROW], P[2][VROW], Q[2][VROW];
    float nd[2 * TILE][4] __attribute__((aligned(16)));
    uint8_t lo[2 * TILE], hi[2 * TILE];
    const uint8_t *p = o->p;
    const int nv = nx / VL;

    for (int i = 0; i < nx; i++)
    {
        double x = X[i] * o->f + o->ox;
        int ix = down(x);
        dxs[i] = (float)(x - ix);
        if (!n || at[n - 1] < ix) at[n++] = ix;
        s0[i] = at[n - 1] == ix ? n - 1 : n - 2;
        if (at[n - 1] < ix + 1) at[n++] = ix + 1;
        s1[i] = s0[i] + 1;
    }
    memcpy(dx, dxs, nx * sizeof(float));
    for (int i = 0; i < nv; i++) sx[i] = fade(dx[i]);
    for (int i = 0; i < n; i++)
    {
        uint8_t a = p[at[i] & 0xff] + o->k;
        lo[i] = p[a]; hi[i] = p[a + 1];
    }

    int have[2] = {INT32_MIN, INT32_MIN};
    for (int j = 0; j < nz; j++)
    {
        double z = Z[j] * o->f + o->oz;
        int iz = down(z);
        float dz = (float)(z - iz);
        for (int k = 0; k < 2; k++)
        {
            int l = iz + k, s = l & 1;
            if (have[s] == l) continue;
            have[s] = l;
            for (int i = 0; i < n; i++)
            {
                const float *a = o->g0[p[(uint8_t)(lo[i] + l)] & 15], *b = o->g1[p[(uint8_t)(hi[i] + l)] & 15];
                for (int c = 0; c < 4; c++) nd[i][c] = a[c] + b[c];
            }
            for (int i = 0; i < nv; i++)
            {
                vf a[3], b[3];
                get_planes(nd, s0 + i * VL, a);
                get_planes(nd, s1 + i * VL, b);
                P[s][i] = vlerp(sx[i], a[0] * dx[i] + a[2], b[0] * (dx[i] - 1.0f) + b[2]);
                Q[s][i] = vlerp(sx[i], a[1], b[1]);
            }
        }
        int s = iz & 1;
        vf vz = SPLAT(dz), tz = fade(vz);
        for (int i = 0; i < nv; i++)
            val[j * nv + i] += vlerp(tz, P[s][i] + vz * Q[s][i], P[!s][i] + (vz - 1.0f) * Q[!s][i]);
    }
}

static void find_boxes(Scratch *s, int b)
{
    s->tile.boxes |= 1ULL << b;
    for (int j = 0; j < BL; j++)
        for (int k = 0; k < BV; k++)
        {
            int i = (b / NB * BL + j) * VROW + b % NB * BV + k;
            float *r = s->box[i];
            r[0] = lowest(s->tu[i]); r[1] = highest(s->tu[i]); r[2] = lowest(s->tv[i]); r[3] = highest(s->tv[i]);
        }
}

/* the vectors of one block in a list, from number k on up to end, and the lowest and highest tu and tv there */
typedef double vd __attribute__((vector_size(32)));
typedef struct { int k, end, b; vd box; } Group;

static int find_groups(Scratch *s, const short *list, int n, Group *g)
{
    int c = 0;
    for (int k = 0; k < n; g++, c++)
    {
        const int b = BLOCK(list[k]);
        if (!(s->tile.boxes >> b & 1)) find_boxes(s, b);
        float u0 = FAR, u1 = -FAR, v0 = FAR, v1 = -FAR;
        for (g->k = k, g->b = b; k < n && BLOCK(list[k]) == b; k++)
        {
            const float *r = s->box[list[k]];
            u0 = r[0] < u0 ? r[0] : u0; u1 = r[1] > u1 ? r[1] : u1; v0 = r[2] < v0 ? r[2] : v0; v1 = r[3] > v1 ? r[3] : v1;
        }
        g->end = k; g->box = (vd){u0, u1, v0, v1};
    }
    return c;
}

/* adds an octave at the cells of the vectors in the list, where the shift moves them */
static void add_cells(Scratch *s, const Octave *o, const short *list, const Group *g, int groups, vf *val)
{
    enum { MOST = 24 };         /* lattice points across a block: (7 + 2 * 9.7) * 0.51 + 3 at most */
    typedef int32_t v4 __attribute__((vector_size(16)));
    const Tile *t = &s->tile;
    const uint8_t *p = o->p;
    const float f4 = (float)(4 * o->f);
    const double X = (t->x0 + 3.5) * o->f + o->ox, Z = (t->z0 + 3.5) * o->f + o->oz, F = o->f * BL;
    for (; groups; groups--, g++)
    {
        /* the lattice points around all of them, a bit more for the rounding */
        const double x0 = X + g->b % NB * F, z0 = Z + g->b / NB * F;
        const vd r = g->box * (double)f4 + (vd){x0 - 1e-3, x0 + 1e-3, z0 - 1e-3, z0 + 1e-3};
        v4 e = __builtin_convertvector(r, v4);
        const vd back = __builtin_convertvector(e, vd);
        e -= (v4){r[0] < back[0], r[1] < back[1], r[2] < back[2], r[3] < back[3]};
        const int gx = e[0], w = e[1] - gx + 2, gz = e[2], h = e[3] - gz + 2;
        const vf fx = SPLAT((float)(x0 - gx)), fz = SPLAT((float)(z0 - gz));
        float nd[MOST * MOST][4] __attribute__((aligned(16)));
        for (int i = 0; i < w; i++)
        {
            uint8_t a = p[(gx + i) & 0xff] + o->k;
            const uint8_t *l = o->q + ((p[a] + gz) & 0xff), *u = o->q + ((p[a + 1] + gz) & 0xff);
            for (int j = 0; j < h; j++)
            {
                const float *g0 = (const float *)((const char *)o->g0 + l[j]), *g1 = (const float *)((const char *)o->g1 + u[j]);
                for (int c = 0; c < 4; c++) nd[i * h + j][c] = g0[c] + g1[c];
            }
        }
        vf c[4][3] = {{{0}}};
        int last = -1;          /* the lattice cell that c is for, if all cells of the vector before were in one */
        for (int k = g->k; k < g->end; k++)
        {
            const int i = list[k];
            vf x = fx + s->tu[i] * f4, z = fz + s->tv[i] * f4;
            const vi ix = __builtin_convertvector(x, vi), iz = __builtin_convertvector(z, vi), q = ix * h + iz;
            int32_t at[VL] __attribute__((aligned(VL * 4)));
            memcpy(at, &q, sizeof at);
            x -= __builtin_convertvector(ix, vf); z -= __builtin_convertvector(iz, vf);
            if (any(q != at[0]))
            {
                get_planes(nd, at, c[0]); get_planes(nd + h, at, c[1]); get_planes(nd + 1, at, c[2]); get_planes(nd + h + 1, at, c[3]);
                last = -1;
            }
            else if (last != at[0])
            {
                last = at[0];
                for (int a = 0; a < 3; a++)
                {
                    c[0][a] = SPLAT(nd[last][a]); c[1][a] = SPLAT(nd[last + h][a]);
                    c[2][a] = SPLAT(nd[last + 1][a]); c[3][a] = SPLAT(nd[last + h + 1][a]);
                }
            }
            vf x1 = x - 1.0f, z1 = z - 1.0f, a = fade(x), d = fade(z);
            val[i] += vlerp(d,
                vlerp(a, c[0][0] * x + c[0][1] * z + c[0][2], c[1][0] * x1 + c[1][1] * z + c[1][2]),
                vlerp(a, c[2][0] * x + c[2][1] * z1 + c[2][2], c[3][0] * x1 + c[3][1] * z1 + c[3][2]));
        }
    }
}

/* adds octaves of a climate value at the vectors in the list */
static void add_octaves(Scratch *s, int axis, int from, int to, const short *list, int n, vf *val)
{
    const Tile *t = &s->tile;
    if (!n || from == to) return;
    if (t->step == 1)
    {
        Group g[NB * NB];
        const int groups = find_groups(s, list, n, g);
        for (int i = from; i < to; i++) add_cells(s, &t->w->oct[axis][i], list, g, groups, val);
        return;
    }
    vf sum[VN];
    double X[TILE], Z[TILE];
    memset(sum, 0, sizeof sum);
    for (int i = 0; i < TILE; i++) { X[i] = t->x0 + i * t->step; Z[i] = t->z0 + i * t->step; }
    for (int i = from; i < to; i++) add_grid(&t->w->oct[axis][i], X, TILE, Z, TILE, sum);
    for (int k = 0; k < n; k++) val[list[k]] += sum[list[k]];
}

/* --------------------------------------------------------------------------------------------------- the polynomials */

/* the polynomial through 5 nodes, as the coefficients for the powers of the distance from the middle one, where 1 is the
   distance between two nodes times q */
static inline __attribute__((always_inline)) void through5(const float *g0, const float *g1, const float *g2, const float *g3, const float *g4,
    float q, float c[5][NB])
{
    for (int b = 0; b < NB; b++)
    {
        float d1 = g3[b] - g1[b], d2 = g4[b] - g0[b], s1 = g1[b] + g3[b], s2 = g0[b] + g4[b], m = g2[b];
        c[0][b] = m;
        c[1][b] = (8 * d1 - d2) * (q / 12);
        c[2][b] = (16 * s1 - s2 - 30 * m) * (q * q / 24);
        c[3][b] = (d2 - 2 * d1) * (q * q * q / 12);
        c[4][b] = (s2 - 4 * s1 + 6 * m) * (q * q * q * q / 24);
    }
}

/* How far a polynomial can be from an octave of amplitude 1, for |x| and |z| up to 2 (8 cells from the middle of the block).

   On a plane, the noise is a sum over the lattice points (i, j) of a WX_i(x) W_j(z) + b W_i(x) WX_j(z) + c W_i(x) W_j(z),
   where W_i(x) = 1 - fade(|x - i|) up to a distance of 1 and 0 from there on, and WX_i(x) = W_i(x) (x - i). The gradients
   g and h below and above the plane, that is at a height of y between them, give a = (1 - t) g.x + t h.x, b the same with
   z, and c = (1 - t) y g.y - t (1 - y) h.y with t = fade(y). All parts of a gradient are 0 or 1 or -1, so |a| and |b| are
   at most 1 and |c| is at most (1 - t) y + t (1 - y) <= 1/2.

   The polynomial is what the interpolation I gives in both directions, and that is linear. So it is off by the same sum
   with the products U(x) V(z) replaced by U V - IU IV = U dV + V dU - dU dV, where dU = U - IU. With the sums over all
   lattice lines D0 = sum |dW_i| and D1 = sum |dWX_i| in each direction, and as sum |W_i| = 1 and sum |WX_i| <= 1/2 (it is
   (1 - t) d + t (1 - d) again), it is at most
       (D1x + D0z / 2 + D1x D0z) + (D1z + D0x / 2 + D1z D0x) + (D0x + D0z + D0x D0z) / 2 <= ex + ez + ex ez, e = D0 + D1.
   No e is over 0.1083, so that is at most 1.055 (ex + ez).

   These are the largest e for |x| <= 2, in 1/100000 and 2% more than what was found. They depend on the length of a
   lattice cell and on where in it the middle node is. The first index is for the distance of the nodes and what part of
   a lattice cell that is: 4 cells and 1/4, 1/8, 1/16, 1/32, 1/64 or less, then 8 cells and 1/16, 1/32, 1/64 or less. In
   the second half of a noise it is 337/331 times that, which is included. The second index is the distance of the node to
   the closest lattice point in 1/64 */
static const float OFF[8][32] = {
    {9363, 9526, 9579, 9600, 9593, 9477, 9130, 9267, 9337, 9341, 9292, 9627, 10308, 10717, 10830, 10826,
     10609, 10048, 9184, 8132, 8251, 8687, 8967, 9097, 9111, 9091, 8961, 8728, 8414, 8043, 7634, 7205},
    {1441, 1521, 1524, 1493, 1371, 1490, 1693, 1729, 1720, 1591, 1300, 928, 631, 435, 422, 416,
     403, 389, 375, 361, 347, 334, 320, 306, 292, 278, 264, 250, 236, 224, 224, 224},
    {198, 198, 207, 246, 246, 186, 90, 23, 17, 16, 16, 15, 15, 14, 14, 14, 13, 13, 12, 12, 11, 11, 10, 10, 10, 9, 9, 8, 8, 8, 8, 8},
    {26, 32, 32, 13, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1},
    {5, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1},
    {96, 116, 124, 114, 66, 28, 10, 7, 7, 7, 7, 6, 6, 6, 6, 6, 6, 5, 5, 5, 5, 5, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4},
    {15, 17, 10, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1},
    {3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1},
};

/* Finds the polynomials of the octaves first..end of a climate value and adds them to the ones with number from, as number
   to. The nodes are h pixels apart, at most 0.255 of a lattice cell. A block uses 5 x 5 of them, and the one in the middle
   of those is in its own middle */
static inline __attribute__((always_inline)) void fit_nodes(Scratch *s, int axis, int first, int end, int h, int nx, int nz, int from, int to)
{
    enum { COLS = 24, ROWS = 19, LINES = 8 };
    const Tile *t = &s->tile;
    const double x0 = t->x0 + (3.5 - 2 * h) * t->step, z0 = t->z0 + (3.5 - 2 * h) * t->step;
    const int each = 8 / h, nv = nx / VL;           /* nodes from one block to the next */
    vf val[ROWS * COLS / VL];
    float cx[ROWS][5][NB], cz[5][NB], ex[NB] = {0}, ez[NB] = {0};
    memset(val, 0, nx * nz * sizeof(float));
    for (int i = first; i < end; i++)
    {
        const Octave *o = &t->w->oct[axis][i];
        const double f = o->f * t->step * h;
        int32_t at[2][COLS] __attribute__((aligned(32)));
        float d[2][COLS], wz[4][COLS];
        vf wx[4][COLS / VL], P[LINES][COLS / VL], Q[LINES][COLS / VL];
        split(x0 * o->f + o->ox, f, nx, at[0], d[0]);
        split(z0 * o->f + o->oz, f, nz, at[1], d[1]);
        factors(d[0], nx, (float *)wx[0], (float *)wx[1], (float *)wx[2], (float *)wx[3]);
        factors(d[1], nz, wz[0], wz[1], wz[2], wz[3]);

        const float *e = OFF[h == 4 ? (f > 0.2 ? 0 : f > 0.1 ? 1 : f > 0.05 ? 2 : f > 0.025 ? 3 : 4) : f > 0.05 ? 5 : f > 0.025 ? 6 : 7];
        for (int b = 0; b < NB; b++)
        {
            int k = (int)(d[0][b * each + 2] * 64), l = (int)(d[1][b * each + 2] * 64);
            ex[b] += o->amp * 1.055e-5f * e[k < 32 ? k : k < 64 ? 63 - k : 0];
            ez[b] += o->amp * 1.055e-5f * e[l < 32 ? l : l < 64 ? 63 - l : 0];
        }

        /* the lattice points along x, and then what every line of them gives for the columns of nodes */
        const int gx = at[0][0], n = at[0][nx - 1] - gx + 2, gz = at[1][0], lines = at[1][nz - 1] - gz + 2;
        const uint8_t *p = o->p, *lo[LINES], *hi[LINES];
        for (int k = 0; k < nx; k++) at[0][k] -= gx;
        for (int k = 0; k < n; k++)
        {
            uint8_t a = p[(gx + k) & 0xff] + o->k;
            lo[k] = o->q + ((p[a] + gz) & 0xff); hi[k] = o->q + ((p[a + 1] + gz) & 0xff);
        }
        for (int l = 0; l < lines; l++)
        {
            float nd[LINES][4] __attribute__((aligned(16)));
            for (int k = 0; k < n; k++)
            {
                const float *g0 = (const float *)((const char *)o->g0 + lo[k][l]), *g1 = (const float *)((const char *)o->g1 + hi[k][l]);
                for (int c = 0; c < 4; c++) nd[k][c] = g0[c] + g1[c];
            }
            for (int k = 0; k < nv; k++)
            {
                vf a[3], b[3];
                get_planes(nd, at[0] + k * VL, a);
                get_planes(nd + 1, at[0] + k * VL, b);
                P[l][k] = a[2] * wx[0][k] + a[0] * wx[1][k] + b[2] * wx[2][k] + b[0] * wx[3][k];
                Q[l][k] = a[1] * wx[0][k] + b[1] * wx[2][k];
            }
        }
        for (int j = 0; j < nz; j++)
        {
            const int l = at[1][j] - gz;
            for (int k = 0; k < nv; k++)
                val[j * nv + k] += P[l][k] * wz[0][j] + Q[l][k] * wz[1][j] + P[l + 1][k] * wz[2][j] + Q[l + 1][k] * wz[3][j];
        }
    }
    for (int j = 0; j < nz; j++)
    {
        const float *r = (const float *)val + j * nx;
        float g[5][NB];
        for (int k = 0; k < 5; k++)
            for (int b = 0; b < NB; b++) g[k][b] = r[b * each + k];
        through5(g[0], g[1], g[2], g[3], g[4], 4.f / h, cx[j]);
    }
    for (int bz = 0; bz < NB; bz++)
    {
        float (*r)[5][NB] = cx + bz * each;
        for (int k = 0; k < 5; k++)
        {
            through5(r[0][k], r[1][k], r[2][k], r[3][k], r[4][k], 4.f / h, cz);
            for (int l = 0; l < 5; l++)
                for (int b = 0; b < NB; b++) s->co[to][bz][l * 5 + k][b] = cz[l][b] + (from == to ? 0 : s->co[from][bz][l * 5 + k][b]);
        }
        /* the octaves from number from are in there too, with what those are off by */
        const float *slack = t->fit[axis].slack, *with = s->err[from] + bz * NB;
        for (int b = 0; b < NB; b++) s->err[to][bz * NB + b] = ex[b] + ez[bz] + (from == to ? slack[0] : with[b] + (slack[1] - slack[0]));
    }
}

/* finds the polynomials of a climate value */
static void fit_axis(Scratch *s, int a)
{
    const Fit *f = &s->tile.fit[a];
    if (f->h == 8) fit_nodes(s, a, 0, f->coarse, 8, 16, 12, a, a);
    else fit_nodes(s, a, 0, f->coarse, 4, 24, 19, a, a);
    if (f->end > f->coarse) fit_nodes(s, a, f->coarse, f->end, 4, 24, 19, a, a + ALL);
    else { memcpy(s->co[a + ALL], s->co[a], sizeof s->co[a]); memcpy(s->err[a + ALL], s->err[a], sizeof s->err[a]); }
    for (int b = 0; b < NB * NB; b++) s->err[a + ALL][b] += s->tile.w->rest[a][f->end];
}

/* finds the range that a climate value is in for some blocks */
static void find_range(Scratch *s, int a, uint64_t blocks)
{
    if (!(s->tile.fitted >> a & 1)) fit_axis(s, a);
    s->tile.fitted |= 1 << a;
    for (int bz = 0; bz < NB; bz++)
    {
        if (!(blocks >> bz * NB & 0xff)) continue;
        /* the constant part and how far the rest can get away from it */
        const float (*c)[NB] = (const float (*)[NB])s->co[a + ALL][bz], *u = s->ru + bz * NB, *v = s->rv + bz * NB;
        float *e = s->err[a + ALL] + bz * NB, *f = s->err[a] + bz * NB;
        for (int b = 0; b < NB; b++) if (blocks >> bz * NB >> b & 1 && (u[b] > 2 || v[b] > 2)) e[b] = f[b] = FAR;   /* the polynomials don't reach that far */
        float lo[NB] __attribute__((aligned(32))), hi[NB] __attribute__((aligned(32)));
        for (int b = 0; b < NB; b++)
        {
            float y = 0;
            for (int l = 4; l >= 0; l--)
            {
                float x = fabsf(c[l * 5 + 4][b]);
                for (int k = 3; k >= 0; k--) x = x * u[b] + (l + k ? fabsf(c[l * 5 + k][b]) : 0);
                y = y * v[b] + x;
            }
            y = y * 1.00001f + e[b];        /* the sum of positive numbers is rounded less than that */
            lo[b] = c[0][b] - y; hi[b] = c[0][b] + y;
        }
        for (int i = 0; i < BV; i++)
        {
            memcpy(&s->range[a][bz * BV + i].lo, lo + i * VL, sizeof(vf));
            memcpy(&s->range[a][bz * BV + i].hi, hi + i * VL, sizeof(vf));
        }
    }
}

/* the polynomial number a at the cells of a vector */
static inline vf poly(const Scratch *s, int a, int i)
{
    const float (*c)[NB] = (const float (*)[NB])&s->co[a][i / (VROW * BL)][0][i % VROW / BV];
    vf x = s->tu[i], z = s->tv[i], r = {0};
    for (int l = 4; l >= 0; l--)
    {
        vf y = SPLAT(c[l * 5 + 4][0]);
        for (int k = 3; k >= 0; k--) y = y * x + c[l * 5 + k][0];
        r = r * z + y;
    }
    return r;
}

/* ------------------------------------------------------------------------------------------------------- the surface */

/* the number of edges that are not over x, which is the band of x, if that is known to be from lo to hi */
static inline vi band(vf x, const float *e, int lo, int hi)
{
    vi b = (vi){0} + lo;
    for (int k = lo; k < hi; k++) b -= x >= e[k];
    return b;
}

static void block_bands(Scratch *s, int a, uint64_t blocks)
{
    const Plan *p = s->tile.g->p;
    find_range(s, a, blocks);
    for (int i = 0; i < NB * NB / VL; i++)
    {
        if (!(blocks >> i * VL & LANES)) continue;
        vi lo = band(s->range[a][i].lo, p->e[a], 0, p->ne[a]), hi = band(s->range[a][i].hi, p->e[a], 0, p->ne[a]);
        for (int k = 0; k < VL; k++) { s->lo[a][i * VL + k] = lo[k]; s->hi[a][i * VL + k] = hi[k]; }
    }
}

static void fill_block(Scratch *s, int b, int st)
{
    for (int j = 0; j < BL; j++)
        for (int k = 0; k < BV; k++) s->state[(b / NB * BL + j) * VROW + b % NB * BV + k] = (vi){0} + st;
}

#define EACH_BLOCK(b, m) for (uint64_t m_ = (m); m_; m_ &= m_ - 1) for (int b = __builtin_ctzll(m_), once_ = 1; once_; once_ = 0)

/* what some blocks are by the bands they can be in. Returns those that can be more than one thing */
static uint64_t block_states(Scratch *s, uint64_t open)
{
    enum { MOST = 24 };
    const Plan *p = s->tile.g->p;
    uint16_t pre[NB * NB][MOST];        /* the combinations of bands it can be in that are not known yet */
    uint8_t np[NB * NB];                /* how many, or 0 when there are different things already */
    short seen[NB * NB];                /* what the other combinations are, or -1 */
    for (int b = 0; b < NB * NB; b++) { np[b] = 1; pre[b][0] = 0; seen[b] = -1; }
    for (int k = 0; k < p->n && open; k++)
    {
        int a = p->ax[k], ne = p->ne[a] + 1;
        block_bands(s, a, open);
        EACH_BLOCK(b, open)
        {
            uint16_t to[MOST];
            int n = 0, l = s->lo[a][b], h = s->hi[a][b], one = seen[b], mixed = 0;
            if (!np[b]) continue;
            for (int i = 0; i < np[b]; i++)
                for (int j = l; j <= h; j++)
                {
                    int q = pre[b][i] * ne + j, c = p->known[k][q];
                    if (c == NONE) { if (n < MOST) to[n++] = q; else mixed = 1; }
                    else if (one < 0) one = c;
                    else mixed |= one != c;
                }
            memcpy(pre[b], to, n * sizeof(uint16_t));
            np[b] = mixed ? 0 : n;
            seen[b] = one;
            if (!mixed && !n) { fill_block(s, b, one); open &= ~(1ULL << b); }
        }
    }
    if (!open || !p->ne[C]) return open;
    block_bands(s, C, open);
    EACH_BLOCK(b, open)
    {
        int one = seen[b], mixed = !np[b];
        for (int i = 0; i < np[b]; i++)
            for (int j = s->lo[C][b]; j <= s->hi[C][b]; j++)
            {
                int c = p->row[pre[b][i]] >> (8 * j) & 0xff;
                if (one < 0) one = c;
                mixed |= one != c;
            }
        if (!mixed) { fill_block(s, b, one); open &= ~(1ULL << b); }
    }
    return open;
}

/* the vectors of some blocks, block by block */
static int list_blocks(uint64_t blocks, short *list)
{
    int n = 0;
    EACH_BLOCK(b, blocks)
        for (int j = 0; j < BL; j++)
            for (int k = 0; k < BV; k++) list[n++] = (b / NB * BL + j) * VROW + b % NB * BV + k;
    return n;
}

/* table[i] for every lane */
static inline vi look_up(const uint8_t *table, vi i)
{
    vi r = {0};
    for (unsigned m = LANES; m;)
    {
        int v = i[__builtin_ctz(m)];
        vi in = i == v;
        r |= in & table[v];
        m &= ~bits(in);
    }
    return r;
}

/* Decides the cells of a vector that are known if continentalness is x and off by at most err. Returns those that are not */
static inline vi settle(Scratch *s, int i, vf x, vf err)
{
    const Plan *p = s->tile.g->p;
    const int ne = p->ne[C];
    const float *e = p->e[C];
    const vf lo = x - err, hi = x + err;
    vi ask = s->state[i] == NONE;
    unsigned m = bits(ask);
    if (!m) return ask;
    const int v = s->idx[i][__builtin_ctz(m)];
    if (!any(ask & (s->idx[i] != v)))
    {   /* the same row for all of them, only the edges where something changes */
        uint64_t q = p->row[v];
        int c = q & 0xff;
        vi st = (vi){0} + c;
        for (int k = 0; k < ne; k++)
        {
            int d = (q >>= 8) & 0xff;
            if (d == c) continue;
            vi a = lo >= e[k];
            st = choose(a, (vi){0} + d, st);
            ask &= a == (hi >= e[k]);
            c = d;
        }
        s->state[i] = choose(ask, st, s->state[i]);
        return s->state[i] == NONE;
    }
    int32_t at[VL], from[VL], to[VL], st[VL] __attribute__((aligned(VL * 4)));
    vi a = band(lo, e, 0, ne), b = band(hi, e, 0, ne);
    memcpy(at, &s->idx[i], sizeof at); memcpy(from, &a, sizeof a); memcpy(to, &b, sizeof b); memcpy(st, &s->state[i], sizeof st);
    for (; m; m &= m - 1)
    {
        const int k = __builtin_ctz(m);
        uint64_t q = p->row[at[k]] >> (8 * from[k]);
        int c = q & 0xff, same = 1;
        for (int l = from[k]; l < to[k]; l++) same &= c == (int)((q >>= 8) & 0xff);
        if (same) st[k] = c;
    }
    memcpy(&s->state[i], st, sizeof st);
    return s->state[i] == NONE;
}

/* adds the octaves after the coarse ones to val for the vectors that don't have them yet */
static void get_fine(Scratch *s, int a, const short *list, int n)
{
    short *new = s->new;
    int m = 0;
    for (int j = 0; j < n; j++)
    {
        const int i = list[j];
        if (s->got[i] & FINE_IN << a) continue;
        s->got[i] |= FINE_IN << a;
        s->val[a][i] = (vf){0};
        new[m++] = i;
    }
    add_octaves(s, a, s->tile.fit[a].coarse, s->tile.w->noct[a], new, m, s->val[a]);
}

/* and this all octaves */
static void get_all(Scratch *s, int a, const short *list, int n)
{
    short *new = s->new;
    int m = 0;
    get_fine(s, a, list, n);
    for (int j = 0; j < n; j++)
    {
        const int i = list[j];
        if (s->got[i] & ALL_IN << a) continue;
        s->got[i] |= ALL_IN << a;
        new[m++] = i;
    }
    add_octaves(s, a, 0, s->tile.fit[a].coarse, new, m, s->val[a]);
}

/* replaces x by what cubiomes gets for a climate value in some cells of a vector */
static vf ask_cubiomes(const Scratch *s, int a, int i, vf x, vi which)
{
    const Tile *t = &s->tile;
    for (unsigned m = bits(which); m; m &= m - 1)
    {
        int k = __builtin_ctz(m);
        x[k] = exact_value(t->w, a, (int)t->x0 + (i % VROW * VL + k) * t->step, (int)t->z0 + i / VROW * t->step, t->step);
    }
    return x;
}

/* the climate value a for the cells of some vectors, to find the band that each of them is in and add that to idx */
static void find_bands(Scratch *s, int a, const short *live, int n)
{
    const Tile *t = &s->tile;
    const float *e = t->g->p->e[a];
    const int ne = t->g->p->ne[a] + 1;
    const float near = t->w->near[a];
    short *more = s->more;
    int m = 0;
    for (int j = 0; j < n; j++)
    {
        int i = live[j], b = BLOCK(i), l = s->lo[a][b], h = s->hi[a][b];
        vi lo = (vi){0} + l;
        s->idx[i] *= ne;
        if (l < h)
        {
            if (t->step > 1) { more[m++] = i; continue; }
            vf x = poly(s, a + ALL, i), err = SPLAT(s->err[a + ALL][b]);
            lo = band(x - err, e, l, h);
            if (any((lo != band(x + err, e, l, h)) & (s->state[i] == NONE))) { more[m++] = i; continue; }
        }
        s->idx[i] += lo;
    }
    if (m && t->step == 1 && t->fit[a].coarse < t->w->noct[a])
    {   /* only the coarse octaves from the polynomial */
        int q = 0;
        get_fine(s, a, more, m);
        for (int j = 0; j < m; j++)
        {
            int i = more[j], b = BLOCK(i), l = s->lo[a][b], h = s->hi[a][b];
            vf x = poly(s, a, i) + s->val[a][i], err = SPLAT(s->err[a][b]);
            vi lo = band(x - err, e, l, h);
            if (any((lo != band(x + err, e, l, h)) & (s->state[i] == NONE))) more[q++] = i;
            else s->idx[i] += lo;
        }
        m = q;
    }
    get_all(s, a, more, m);
    for (int j = 0; j < m; j++)
    {
        int i = more[j], b = BLOCK(i), l = s->lo[a][b], h = s->hi[a][b];
        vf x = s->val[a][i];
        vi open = (band(x - near, e, l, h) != band(x + near, e, l, h)) & (s->state[i] == NONE);
        if (any(open)) x = ask_cubiomes(s, a, i, x, open);
        s->idx[i] += band(x, e, l, h);
    }
}

/* the surface biomes of the cells of some blocks */
static void cell_states(Scratch *s, uint64_t open)
{
    const Tile *t = &s->tile;
    const World *w = t->w;
    const Plan *p = t->g->p;
    short *live = s->live, *some = s->some;
    uint64_t plain = 0;     /* blocks where only continentalness makes a difference */
    int m = 0, n;
    EACH_BLOCK(b, open)
    {
        int one = 1, x = 0;
        for (int k = 0; k < p->n; k++) { int a = p->ax[k]; one &= s->lo[a][b] == s->hi[a][b]; x = x * (p->ne[a] + 1) + s->lo[a][b]; }
        plain |= (uint64_t)one << b;
        for (int j = 0; j < BL; j++)
            for (int k = 0; k < BV; k++)
            {
                int i = (b / NB * BL + j) * VROW + b % NB * BV + k;
                s->idx[i] = (vi){0} + (one ? x : 0); s->state[i] = (vi){0} + NONE;
            }
    }
    n = list_blocks(open & ~plain, live);
    for (int k = 0; k < p->n && n; k++)
    {
        int q = 0;
        find_bands(s, p->ax[k], live, n);
        for (int j = 0; j < n; j++)
        {   /* those that are known already don't need the other values */
            int i = live[j];
            s->state[i] = look_up(p->known[k], s->idx[i]);
            if (any(s->state[i] == NONE)) live[q++] = i;
        }
        n = q;
    }

    /* continentalness where it makes a difference, with one more pair of octaves every time */
    if (!p->ne[C]) return;
    const int from = t->fit[C].coarse, end = t->fit[C].end;
    short *all = s->more;
    int c = list_blocks(open & plain, all);
    memcpy(all + c, live, n * sizeof(short));
    n += c;
    if (t->step > 1)
    {   /* a grid is as fast at once, and the cells are far apart, so the polynomials don't help much */
        memcpy(some, all, n * sizeof(short));
        m = n; n = 0;
    }
    for (int j = 0; j < n; j++)
    {
        int i = all[j];
        s->rough[i] = poly(s, C + ALL, i);
        s->val[C][i] = (vf){0};
        if (any(settle(s, i, s->rough[i], SPLAT(s->err[C + ALL][BLOCK(i)])))) some[m++] = i;
    }
    for (int o = end; o < w->noct[C] && m && n; o += 2)
    {
        int q = 0;
        add_octaves(s, C, o, o + 2, some, m, s->val[C]);
        for (int j = 0; j < m; j++)
        {
            int i = some[j];
            vf err = SPLAT(s->err[C + ALL][BLOCK(i)] - w->rest[C][end] + w->rest[C][o + 2]);
            if (any(settle(s, i, s->rough[i] + s->val[C][i], err))) some[q++] = i;
        }
        m = q;
    }
    if (n && from < w->noct[C])
    {
        int q = 0;
        add_octaves(s, C, from, end, some, m, s->val[C]);
        for (int j = 0; j < m; j++) s->got[some[j]] |= FINE_IN << C;
        for (int j = 0; j < m; j++)
        {
            int i = some[j];
            if (any(settle(s, i, poly(s, C, i) + s->val[C][i], SPLAT(s->err[C][BLOCK(i)])))) some[q++] = i;
        }
        m = q;
    }
    get_all(s, C, some, m);
    for (int j = 0; j < m; j++)
    {
        int i = some[j];
        vi left = settle(s, i, s->val[C][i], SPLAT(w->near[C]));
        if (any(left)) settle(s, i, ask_cubiomes(s, C, i, s->val[C][i], left), (vf){0});
    }
}

/* ------------------------------------------------------------------------------------------------ below the surface */

/* how many of the places are below x. They go up, and there is room for PLACES with FAR in the rest */
static inline int below(const float *at, float x)
{
    unsigned m = 0;
    for (int i = 0; i < PLACES / VL; i++)
    {
        vf v;
        memcpy(&v, at + i * VL, sizeof v);
        m |= bits(v < x) << i * VL;
    }
    return __builtin_ctz(~m);
}

/* the ranges of the three values that the terrain depends on, and the lowest and highest number in all lanes */
typedef struct
{
    Span c, e, r;
    float c0, c1, e0, e1, r0, r1;
    int lo0, lo1, hi0, hi1;     /* the pieces of the curves that r.lo and r.hi are in */
    uint64_t has;               /* the curves that are known already, and their ranges */
    Span curve[CURVES];
} Place;

/* a curve at a ridges value for every lane, that are in the pieces from..to */
static inline vf curve_at(const Terrain *t, const Curve *v, vf r, int from, int to)
{
    vf y = {0};
    for (int i = from; i <= to; i++)
    {
        const float *c = v->c[i];
        vf d = r - t->at[i ? i - 1 : 0], q = d * c[3] + c[2];
        if (v->deg > 3) q = (((d * c[6] + c[5]) * d + c[4]) * d + c[3]) * d + c[2];
        q = (q * d + c[1]) * d + c[0];
        y = i == from ? q : blend(r > t->at[i - 1], q, y);
    }
    return y;
}

/* the range of a curve: it is at the ends, or where it turns around between them */
static inline Span curve_range(const Terrain *t, Place *p, int k)
{
    if (p->has >> k & 1) return p->curve[k];
    const Curve *v = &t->curve[k];
    vf a = curve_at(t, v, p->r.lo, p->lo0, p->lo1), b = curve_at(t, v, p->r.hi, p->hi0, p->hi1);
    Span y = {vmin(a, b), vmax(a, b)};
    for (int i = 0; i < v->turns; i++)
    {
        const float x = v->turn[i][0], at = v->turn[i][1];
        if (x <= p->r0 || x >= p->r1) continue;
        vi in = (p->r.lo < x) & (p->r.hi > x);
        y.lo = blend(in, vmin(y.lo, SPLAT(at)), y.lo); y.hi = blend(in, vmax(y.hi, SPLAT(at)), y.hi);
    }
    p->has |= 1ULL << k;
    return p->curve[k] = y;
}

static Span erosion_range(const Terrain *t, Place *p, int k);

/* The range of one of the two outer splines, for x in lo..hi. Between two points a and b it is a + S (b - a), where S
   goes up from 0 to 1. That gets lower with a and with b, and for given ones it only goes one way with S, so the lowest
   number is at the lowest a and b and at one end of S */
static inline __attribute__((always_inline)) Span knots_range(const Terrain *t, Place *p, const Knots *k, int outer)
{
    const Span x = outer ? p->c : p->e;
    const int from = below(k->at, outer ? p->c0 : p->e0), to = below(k->at, outer ? p->c1 : p->e1);
    Span y = {{0}}, a = {{0}}, b = {{0}};
    int has = -1;               /* the point that b is at */
    for (int i = from; i <= to; i++)
    {
        const int l = i ? i - 1 : 0, r = i < k->n ? i : i - 1;
#define AT(j) (outer ? erosion_range(t, p, k->of[j]) : curve_range(t, p, k->of[j]))
        a = has == l ? b : AT(l);
        if (k->of[r] == k->of[l]) b = a; else b = AT(r);
#undef AT
        has = r;
        Span v = a;
        if (k->of[r] != k->of[l])
        {
            const float q = 1 / (k->at[r] - k->at[l]);
            vf k0 = vmax((x.lo - k->at[l]) * q, (vf){0}), k1 = vmin((x.hi - k->at[l]) * q, SPLAT(1.0f));
            vf s0 = k0 * k0 * (3.0f - 2.0f * k0), s1 = k1 * k1 * (3.0f - 2.0f * k1), l0 = b.lo - a.lo, h0 = b.hi - a.hi;
            v.lo += vmin(s0 * l0, s1 * l0); v.hi += vmax(s0 * h0, s1 * h0);
        }
        if (from == to) return v;
        vi in = (vi){0} - 1;
        if (i) in &= x.hi >= k->at[l];
        if (i < k->n) in &= x.lo <= k->at[r];
        if (i == from) { y.lo = blend(in, v.lo, SPLAT(FAR)); y.hi = blend(in, v.hi, SPLAT(-FAR)); }
        else { y.lo = blend(in, vmin(y.lo, v.lo), y.lo); y.hi = blend(in, vmax(y.hi, v.hi), y.hi); }
    }
    return y;
}

static __attribute__((noinline)) Span erosion_range(const Terrain *t, Place *p, int k) { return knots_range(t, p, &t->e[k], 0); }

/* The range of the depth. x: the ranges of the climate values.

   Both ends get 1 for the rounding, that is 1678 in 2^-24 for the terrain. It changes by at most 90 with continentalness,
   35 with erosion and 3.5 with the ridges (check.c), and these are off by at most 5, 5 and 40 in 2^-24 between the game's
   numbers and the ones here, which gives 765. The calculation itself is about 3 x 10 steps with numbers under 2 here and
   in the game, for about 120 more, and the turns that curve_init can miss are another 168 */
static Span find_depth(const Tile *t, const Span *x)
{
    const Terrain *l = &RULES.land;
    Place p;
    p.has = 0;
    p.c = span(x[C].lo * 1e-4f, x[C].hi * 1e-4f);
    p.e = span(x[E].lo * 1e-4f, x[E].hi * 1e-4f);
    /* the ridges go up from -1 at a weirdness of 0 to 1 at 2/3 and down again from there, the same for negative ones */
    vf w0 = x[W].lo * 1e-4f, w1 = x[W].hi * 1e-4f, u = vabs(w0), v = vabs(w1);
    vf a = blend((w0 < 0.0f) & (w1 > 0.0f), (vf){0}, vmin(u, v)), b = vmax(u, v);
    u = (vabs(a - 0.6666667f) - 0.33333334f) * -3.0f; v = (vabs(b - 0.6666667f) - 0.33333334f) * -3.0f;
    /* where the polynomials for weirdness don't reach it is -FAR..FAR, and with numbers like that the rounding would be too much */
    p.r.lo = vmax(vmin(u, v), SPLAT(RIDGES_MIN)); p.r.hi = blend((a < 0.6666667f) & (b > 0.6666667f), SPLAT(1.0f), vmax(u, v));
    p.c0 = lowest(p.c.lo); p.c1 = highest(p.c.hi);
    p.e0 = lowest(p.e.lo); p.e1 = highest(p.e.hi);
    p.r0 = lowest(p.r.lo); p.r1 = highest(p.r.hi);
    p.lo0 = below(l->at, p.r0); p.lo1 = below(l->at, highest(p.r.lo));
    p.hi0 = below(l->at, lowest(p.r.hi)); p.hi1 = below(l->at, p.r1);
    Span r = knots_range(l, &p, &l->c, 1);
    return span(t->g->d0 + 10000.0f * r.lo - 1.0f, t->g->d0 + 10000.0f * r.hi + 1.0f);
}

/* the distance of a whole number to a range like in the game, where the end of the range is outside of it */
static inline vf outside(vf x, float lo, float hi) { return vmax(vmax(x - (hi - 1.0f), lo - x), (vf){0}); }

/* the same for the depth: of a cave k, or of the surface if k is 0, that is at both 0 and 10000 */
static inline vf outside_depth(vf x, int k)
{
    if (!k) return vmin(outside(x, 0, 0), outside(x, 10000, 10000));
    return outside(x, RULES.cave[k - 1].lo[D], RULES.cave[k - 1].hi[D]);
}

/* Below the surface the closest biome wins: the surface biome at depth 0 or 1, or one of the caves. who is a cave or -1
   for the surface, and against has a bit for each of the others, 1 for the surface and 2 << k for cave k. Returns the lanes
   it wins for every climate in the ranges, and in lose those where it never does. more: for every lane, the ones that it
   may not win against

   For every other one this finds the range of how much further away that is, the sum over the climate values of the
   difference of the squares of the two distances. The differences depend on one value each and none of them has more
   than one place where it turns around, see Pair, so the ends of the range and that place have their extremes.
   No climate value and no depth is ever further from 0 than FURTHEST, but the ranges can be (where a polynomial doesn't
   reach they go to FAR), so they are cut off there. Then the distances and what two of them add up to are whole numbers
   under 2^24, and only the products and the sums are rounded. There are at most 9 of them after each other, which makes
   less than 9 * 2^-24 of the sum of all |numbers|, and 1e-6 is 16 * 2^-24.
   When two are equally near cubiomes has to decide, so that is neither */
#define FURTHEST 1e6f
static vi contest(const Span *x, int who, unsigned against, vi *lose, vi *more)
{
    Span y[AXES + 1];
    for (int a = 0; a <= AXES; a++) y[a] = span(whole(vmax(x[a].lo, SPLAT(-FURTHEST))), whole(vmin(x[a].hi, SPLAT(FURTHEST))));
    const vf dl = outside_depth(y[D].lo, who + 1), dh = outside_depth(y[D].hi, who + 1);
    vi lost = {0}, left = {0};
    for (against &= ~(1u << (who + 1)); against; against &= against - 1)
    {
        const int k = __builtin_ctz(against);
        const Pair *r = &RULES.pair[who + 1][k];
        vf p = outside_depth(y[D].lo, k), q = outside_depth(y[D].hi, k);
        p = (p - dl) * (p + dl); q = (q - dh) * (q + dh);
        vf lo = vmin(p, q), hi = vmax(p, q);
        if (r->peak != 0)
        {
            vi in = (y[D].lo < 5000.0f) & (y[D].hi >= 4999.0f);
            if (r->peak > 0) hi = blend(in, SPLAT(r->peak), hi); else lo = blend(in, SPLAT(r->peak), lo);
        }
        vf sum = vmax(-lo, hi);
        for (int i = 0; i < r->n; i++)
        {
            const Side *s = &r->side[i];
            const Span v = y[s->axis];
            vf p0 = outside(v.lo, s->l0, s->h0), p1 = outside(v.lo, s->l1, s->h1), q0 = outside(v.hi, s->l0, s->h0), q1 = outside(v.hi, s->l1, s->h1);
            p = (p1 - p0) * (p1 + p0); q = (q1 - q0) * (q1 + q0);
            vf l = vmin(p, q), h = vmax(p, q);
            vi in = (v.lo < s->to) & (v.hi >= s->from);
            l = blend(in, vmin(l, (vf){0}), l); h = blend(in, vmax(h, (vf){0}), h);
            lo += l; hi += h; sum += vmax(-l, h);
        }
        sum *= 1e-6f;
        left |= ~(lo > sum) & (1 << k); lost |= hi < -sum;
    }
    *lose = lost; *more = left;
    return left == 0;
}

/* the weirdness that decides what would be there without the river */
static inline Span bank(Span w)
{
    return span(blend(whole(w.lo) >= 0.0f, SPLAT(501.0f), SPLAT(-501.0f)), blend(whole(w.hi) >= 0.0f, SPLAT(501.0f), SPLAT(-501.0f)));
}

/* Decides the cells of a vector by the ranges of the climate values, for those that are waiting in amb. Returns whether
   there are others left */
static int dig(Scratch *s, int i, Span *x)
{
    const Tile *t = &s->tile;
    const Plan *p = t->g->p;
    const uint8_t *rivals = s->rivals[BLOCK(i)];
    vi lose, win, more, wait = s->amb[i], st = s->state[i];
    x[D] = find_depth(t, x);
    win = contest(x, p->leaf, rivals[0], &lose, &more);
    if (p->leaf >= 0) st = choose(wait & win, (vi){0} + 2, choose(wait & lose, (vi){0}, st));
    else if (p->biome < 0)
    {
        vi left = wait & ~win;
        for (int k = 0; any(left) && k < RULES.ncave; k++)
        {
            vi c = contest(x, k, ~0u >> (31 - RULES.ncave), &lose, &more) & left;
            st = choose(c, (vi){0} + RULES.cave[k].biome, st);
            left &= ~c;
        }
        s->state[i] = st; s->amb[i] = left;
        return any(left);
    }
    else
    {
        vi bridged = st == 1;
        if (any(bridged & wait))
        {   /* a bridged cell has to be on the surface as the river it is, and as what would be there without it */
            vi out;
            x[W] = bank(x[W]);
            win &= contest(x, -1, rivals[1], &out, &more) | ~bridged;
            lose |= out & bridged;
        }
        st = choose(wait & lose, (vi){0}, st);
    }
    s->state[i] = st;
    s->amb[i] = wait &= ~(win | lose);
    return any(wait);
}

/* the caves in some blocks, NONE where cubiomes has to decide */
static void cell_depths(Scratch *s, uint64_t blocks)
{
    enum { ROUGH, FINER, FINE, FULL, STAGES };      /* the polynomials, more of continentalness, only the coarse ones, nothing */
    const Tile *t = &s->tile;
    const Plan *p = t->g->p;
    const World *w = t->w;
    short *list = s->some, *more = s->more;
    const int from = t->fit[C].coarse, end = t->fit[C].end, all = w->noct[C], mid = end + 4 < all ? end + 4 : all;
    uint8_t need[NB * NB];      /* the climate values that make a difference, a bit each */
    int n = 0, m = list_blocks(blocks, list);
    for (int j = 0; j < m; j++)
    {
        int i = list[j];
        if (p->leaf >= 0) { s->amb[i] = (vi){0} - 1; s->state[i] = (vi){0}; }     /* there is no state from the surface */
        else if (p->biome < 0) s->amb[i] = s->state[i] != NONE;
        else s->amb[i] = (s->state[i] == 1) | (s->state[i] == 2);
        if (any(s->amb[i])) list[n++] = i;
    }
    EACH_BLOCK(b, blocks)
    {
        need[b] = 1 << C | 1 << E | 1 << W;
        for (int k = 0; k <= RULES.ncave; k++)
            if ((s->rivals[b][0] | s->rivals[b][1]) >> k & 1) need[b] |= RULES.pair[p->leaf + 1][k].axes;
        if (p->biome < 0) for (int a = 0; a < C; a++) need[b] |= RULES.cave_axis[a] << a;
    }
    for (int stage = ROUGH; stage < STAGES && n; stage++)
    {
        if (stage == FINER || stage == FINE)
        {
            int c = 0;
            for (int j = 0; j < n; j++)
            {
                const int i = list[j];
                if (s->got[i] & FINE_IN << C) continue;
                if (stage == FINER) s->val[C][i] = (vf){0}; else s->got[i] |= FINE_IN << C;
                more[c++] = i;
            }
            add_octaves(s, C, stage == FINER ? end : mid, stage == FINER ? mid : all, more, c, s->val[C]);
            if (stage == FINE) add_octaves(s, C, from, end, more, c, s->val[C]);
        }
        for (int a = 0; a < AXES && stage >= FINE; a++)
        {
            int c = 0;
            for (int j = 0; j < n; j++) if (need[BLOCK(list[j])] >> a & 1) more[c++] = list[j];
            if (stage == FINE) get_fine(s, a, more, c); else get_all(s, a, more, c);
        }
        m = 0;
        for (int j = 0; j < n; j++)
        {
            int i = list[j], b = BLOCK(i);
            Span x[AXES + 1];
            for (int a = 0; a < AXES; a++)
            {
                vf y = {0};
                float e = FAR;
                if (!(need[b] >> a & 1)) ;
                else if (s->got[i] & ALL_IN << a) { y = s->val[a][i]; e = w->near[a]; }
                else if (s->got[i] & FINE_IN << a) { y = poly(s, a, i) + s->val[a][i]; e = s->err[a][b]; }
                else
                {
                    y = poly(s, a + ALL, i); e = s->err[a + ALL][b];
                    if (a == C && stage == FINER) { y += s->val[C][i]; e += w->rest[C][mid] - w->rest[C][end]; }
                }
                x[a] = span(y - e, y + e);
            }
            if (dig(s, i, x)) list[m++] = i;
        }
        n = m;
    }
    for (int j = 0; j < n; j++) s->state[list[j]] |= s->amb[list[j]] & NONE;
}

/* ------------------------------------------------------------------------------------------------------ whole blocks */

/* Starts quarters of the tile, and finds out as much as possible about whole blocks there. The others are added to open
   and deep. Returns the blocks that are new */
static uint64_t begin(Scratch *s, uint64_t blocks)
{
    Tile *t = &s->tile;
    const Plan *p = t->g->p;
    uint64_t new = 0;
    for (int q = 0; q < 4; q++) if (blocks & ~t->begun & QUARTER(q)) { place(s, q); new |= QUARTER(q); }
    t->begun |= new;
    uint64_t open = p->leaf < 0 ? block_states(s, new) : 0, left = new, one = 0;
    t->open |= open;
    if (p->leaf < 0 && !t->g->depth) return new;

    if (p->leaf < 0 && p->biome >= 0)
        EACH_BLOCK(b, new & ~open)
        {
            int st = s->state[(b / NB * BL) * VROW + b % NB * BV][0];
            if (!st) left &= ~(1ULL << b); else one |= (uint64_t)(st == 1) << b;
        }
    if (!left) return new;
    for (int a = 0; a < AXES; a++) if (a >= C || RULES.cave_axis[a]) find_range(s, a, left);
    for (int i = 0; i < NB * NB / VL; i++)
    {
        Span x[AXES + 1];
        vi lose, more, bank_more = {0};
        const int b0 = i * VL;
        const unsigned everyone = ~0u >> (31 - RULES.ncave);
        if (!(left >> b0 & LANES)) continue;
        for (int a = 0; a < AXES; a++) x[a] = t->fitted >> a & 1 ? s->range[a][i] : span(SPLAT(-FAR), SPLAT(FAR));
        x[D] = find_depth(t, x);
        unsigned win = bits(contest(x, p->leaf, everyone, &lose, &more)), out = bits(lose);
        if (p->bridge)
        {
            x[W] = bank(x[W]);
            win &= bits(contest(x, -1, everyone, &lose, &bank_more)) | ~(unsigned)((t->open | one) >> b0);
            out |= bits(lose) & (unsigned)(one >> b0);
        }
        for (int b = b0; b < b0 + VL; b++)
        {
            if (!(left >> b & 1)) continue;
            if (win >> (b - b0) & 1) { if (p->leaf >= 0) fill_block(s, b, 2); }
            else if (out >> (b - b0) & 1 && p->biome >= 0) { fill_block(s, b, 0); t->open &= ~(1ULL << b); }
            else { t->deep |= 1ULL << b; s->rivals[b][0] = more[b - b0]; s->rivals[b][1] = bank_more[b - b0]; }
        }
    }
    return new;
}

/* ------------------------------------------------------------------------------------------------------- the results */

/* writes down what the cells of some blocks are */
static void write_blocks(Scratch *s, uint64_t blocks, uint64_t count[TILE], uint64_t pass[TILE])
{
    const Tile *t = &s->tile;
    const int x0 = t->x0, z0 = t->z0;
    for (int j = 0; j < TILE; j++)
    {
        uint64_t c = 0, p = 0, m = 0;
        unsigned in = blocks >> (j / BL * NB) & 0xff;
        for (; in; in &= in - 1)
        {
            int b = __builtin_ctz(in);
            m |= 0xffULL << (b * BL);
            for (int k = 0; k < BV; k++)
            {
                vi st = s->state[j * VROW + b * BV + k];
                int at = b * BL + k * VL;
                unsigned none = bits(st == NONE), one = bits(st == 1), two = bits(st == 2);
                for (; none; none &= none - 1)
                {
                    int v = __builtin_ctz(none), e = exact_state(t->w, t->g, x0 + at + v, z0 + j);
                    one |= (unsigned)(e == 1) << v; two |= (unsigned)(e == 2) << v;
                }
                c |= (uint64_t)two << at; p |= (uint64_t)(one | two) << at;
            }
        }
        count[j] = (count[j] & ~m) | c; pass[j] = (pass[j] & ~m) | p;
    }
}

static void patch_start(const World *w, const Target *g, Scratch *s, int tx, int tz)
{
    set_up(s, w, g, tx * TILE, tz * TILE, 1);
}

static uint64_t patch_blocks(Scratch *s, uint64_t blocks, uint64_t count[TILE], uint64_t pass[TILE])
{
    const Tile *t = &s->tile;
    uint64_t done = begin(s, blocks) & ~(t->open | t->deep), slow = blocks & (t->open | t->deep);
    cell_states(s, t->open & slow);
    cell_depths(s, t->deep & slow);
    write_blocks(s, done | slow, count, pass);
    return done | slow;
}

static void biomes(const World *w, const Target *g, Scratch *s, int x0, int z0, int step, uint8_t out[TAREA])
{
    set_up(s, w, g, x0, z0, step);
    begin(s, ~0ULL);
    cell_states(s, s->tile.open);
    cell_depths(s, s->tile.deep);
    const int32_t *st = (const int32_t *)s->state;
    for (int i = 0; i < TAREA; i++) out[i] = st[i];
    for (int i = 0; i < TAREA; i++)
        if (out[i] == NONE) out[i] = exact_pixel(w, g, x0 + (i & TMASK) * step, z0 + (i >> TBITS) * step, step);
}

#ifndef KERNEL
#define KERNEL KERNEL_ANY
#endif
const Kernel KERNEL = { scratch_make, scratch_drop, patch_start, patch_blocks, biomes };
