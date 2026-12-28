/* fast.c: the biomes of whole tiles of 64 x 64 cells, the same as cubiomes gives cell by cell but many times faster.

   The climate of a tile is worked out in single precision, several cells at a time. That is not exact, but it is never
   off by more than a small part of the game's own unit (1/10000), and it doesn't have to be exact: a biome only changes
   where a value crosses the edge of a climate range. A cell is only decided here if every value is at least NEAR units
   away from every edge that matters. The few cells that are closer are handed to cubiomes, so the result is exact.

   The rest of the speed comes from not calculating what can't change the answer:
   - noises that don't matter for the biome being measured are skipped (an ocean needs only temperature and
     continentalness), and cells already ruled out by one noise don't get the next
   - the fine octaves of continentalness are only added where the coarse ones leave it open
   - the terrain spline is only needed below the height where caves can start

   This file can be compiled with any floating point flags, the rest needs -ffp-contract=off. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <pthread.h>
#include "fast.h"
#include "tables/btree263.h"
#include "tables/btree264.h"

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

typedef float vf __attribute__((vector_size(VL * 4)));
typedef int32_t vi __attribute__((vector_size(VL * 4)));

#define VN (TAREA / VL)     /* vectors in a tile */
#define VROW (TILE / VL)    /* vectors in a row of it */
#define NEAR 2.0f           /* 1 for the rounding down to whole units and for which end of a range belongs to it, 1 for the error */
#define PAD 10              /* the shift noise moves a cell by less than 9.7 cells */
#define NODES 48            /* lattice points across a tile and its padding at the finest octave, 2 cells apart */
#define PERLIN_MAX 1.0364f  /* the most a Perlin noise can be */
#define COARSE 5            /* octaves of continentalness to start with */

#define SPLAT(x) ((x) - (vf){0})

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
static inline vf vmax(vf a, vf b) { return blend(a > b, a, b); }
static inline vf vmin(vf a, vf b) { return blend(a < b, a, b); }
static inline vf vabs(vf a) { return (vf)((vi)a & 0x7fffffff); }
static inline vf fade(vf t) { return t * t * t * (t * (t * 6.0f - 15.0f) + 10.0f); }
static inline vf vlerp(vf t, vf a, vf b) { return a + t * (b - a); }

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
    for (int i = 0; i < VL; i++)
        for (int k = 0; k < 3; k++) g[k][i] = n[ix[i]][k];
#endif
}

/* ---------------------------------------------------------------------------------------------- the biome's climate */

enum { T, H, C, E, W, AXES };                               /* the climate values without the depth */
static const int NP[AXES] = {0, 1, 2, 3, 5};                /* their place in cubiomes' order */
static const int AMOUNT[AXES] = {4, 4, 18, 8, 6};           /* and how many noises each one is */

typedef struct { float lo[AXES], hi[AXES], dlo, dhi; int biome; } Leaf;

typedef struct Rules
{
    int mc;
    int ne[AXES];                   /* the edges inside the surface biomes' climate, and the ends of it */
    float e[AXES][16], lo[AXES], hi[AXES];
    int ncave, cave_axis[AXES];     /* the cave biomes, and whether a value makes a difference between them */
    Leaf cave[8];
    uint8_t beats[8][8];            /* [a][b]: a and b overlap, and a comes first in the tree so it gets the shared part */
    uint8_t *lut;                   /* the surface biome by band: t h e w c */
} Rules;

static Rules RULES[2];
static pthread_once_t rules_once = PTHREAD_ONCE_INIT;

static int cmp_int(const void *a, const void *b)
{
    int32_t x = *(const int32_t *)a, y = *(const int32_t *)b;
    return (x > y) - (x < y);
}

static inline int lut_index(const Rules *r, int t, int h, int e, int w, int c)
{
    return (((t * (r->ne[H] + 1) + h) * (r->ne[E] + 1) + e) * (r->ne[W] + 1) + w) * (r->ne[C] + 1) + c;
}

static void build_rules(Rules *r, int mc, const uint64_t *nodes, int n, const int32_t (*param)[2])
{
    int32_t *e = malloc((2 * n + 3) * sizeof(int32_t));
    r->mc = mc;
    for (int a = 0; a < AXES; a++)
    {
        int m = 0;
        for (int i = 0; i < n; i++)
        {
            if (nodes[i] >> 56 != 0xff) continue;
            const int32_t *d = param[nodes[i] >> 32 & 0xff], *p = param[nodes[i] >> (8 * NP[a]) & 0xff];
            if (d[0] != d[1] || d[0] % 10000) continue;     /* the surface is at the depths 0 and 1, everything else is a cave */
            e[m++] = p[0]; e[m++] = p[1];
        }
        if (a == W) { e[m++] = -500; e[m++] = 0; e[m++] = 500; }    /* for the bridges */
        qsort(e, m, sizeof(int32_t), cmp_int);
        r->lo[a] = e[0]; r->hi[a] = e[m - 1]; r->ne[a] = 0;
        for (int i = 0; i < m; i++)
            if (e[i] != r->lo[a] && e[i] != r->hi[a] && e[i] != e[i - 1]) r->e[a][r->ne[a]++] = e[i];
    }
    free(e);

    /* The surface biomes as a lookup table, the idea is from the JUNO Project's genlut.c by bryce219.
       The tree gives a point in several boxes to the first of them, so fill them in from the last to the first */
    r->lut = calloc(lut_index(r, r->ne[T], r->ne[H], r->ne[E], r->ne[W], r->ne[C]) + 1, 1);
    for (int i = n - 1; i >= 0; i--)
    {
        if (nodes[i] >> 56 != 0xff) continue;
        const int32_t *d = param[nodes[i] >> 32 & 0xff];
        if (d[0] || d[1]) continue;
        int lo[AXES], hi[AXES];
        for (int a = 0; a < AXES; a++)
        {
            const int32_t *p = param[nodes[i] >> (8 * NP[a]) & 0xff];
            lo[a] = hi[a] = 0;
            for (int k = 0; k < r->ne[a]; k++) { lo[a] += p[0] >= r->e[a][k]; hi[a] += p[1] > r->e[a][k]; }
        }
        for (int t = lo[T]; t <= hi[T]; t++)
        for (int h = lo[H]; h <= hi[H]; h++)
        for (int ei = lo[E]; ei <= hi[E]; ei++)
        for (int w = lo[W]; w <= hi[W]; w++)
        for (int c = lo[C]; c <= hi[C]; c++)
            r->lut[lut_index(r, t, h, ei, w, c)] = nodes[i] >> 48 & 0xff;
    }

    for (int i = 0; i < n; i++)
    {
        if (nodes[i] >> 56 != 0xff) continue;
        const int32_t *d = param[nodes[i] >> 32 & 0xff];
        if (d[0] == d[1] && d[0] % 10000 == 0) continue;
        Leaf *l = &r->cave[r->ncave++];
        for (int a = 0; a < AXES; a++)
        {
            l->lo[a] = param[nodes[i] >> (8 * NP[a]) & 0xff][0];
            l->hi[a] = param[nodes[i] >> (8 * NP[a]) & 0xff][1];
            if (l->lo[a] != r->lo[a] || l->hi[a] != r->hi[a]) r->cave_axis[a] = 1;
        }
        l->dlo = d[0]; l->dhi = d[1]; l->biome = nodes[i] >> 48 & 0xff;
    }
    for (int i = 0; i < r->ncave; i++)
        for (int j = i + 1; j < r->ncave; j++)
        {
            const Leaf *a = &r->cave[i], *b = &r->cave[j];
            int in = a->dlo == b->dlo && a->dhi == b->dhi;
            for (int k = 0; k < AXES; k++) in &= a->lo[k] < b->hi[k] && b->lo[k] < a->hi[k];
            r->beats[i][j] = in;
        }
}

static void init_rules(void)
{
    build_rules(&RULES[0], MC_26_3, btree263_nodes, sizeof(btree263_nodes) / sizeof(uint64_t), btree263_param);
    build_rules(&RULES[1], MC_26_4, btree264_nodes, sizeof(btree264_nodes) / sizeof(uint64_t), btree264_param);
}

/* ------------------------------------------------------------------------------------------------------- the noises */

static const int8_t GRAD[16][3] = {
    {1, 1, 0}, {-1, 1, 0}, {1, -1, 0}, {-1, -1, 0}, {1, 0, 1}, {-1, 0, 1}, {1, 0, -1}, {-1, 0, -1},
    {0, 1, 1}, {0, -1, 1}, {0, 1, -1}, {0, -1, -1}, {1, 1, 0}, {0, -1, 1}, {-1, 1, 0}, {0, -1, -1},
};

/* the noise at (x, 0, z), or at (z, x, 0) if swap */
static void octave_init(Octave *o, const PerlinNoise *p, double f, double amp, int swap)
{
    double y = swap ? p->c : p->b, i = floor(y), d = y - i, t = d * d * d * (d * (d * 6 - 15) + 10);
    int gx = swap ? 1 : 0, gy = swap ? 2 : 1, gz = swap ? 0 : 2;
    o->p = p->d; o->f = f; o->k = (int)i & 0xff;
    o->ox = swap ? p->b : p->a; o->oz = swap ? p->a : p->c;
    for (int h = 0; h < 16; h++)
    {
        double a = amp * (1 - t), b = amp * t;
        o->g0[h][0] = a * GRAD[h][gx]; o->g0[h][1] = a * GRAD[h][gz]; o->g0[h][2] = a * GRAD[h][gy] * d; o->g0[h][3] = 0;
        o->g1[h][0] = b * GRAD[h][gx]; o->g1[h][1] = b * GRAD[h][gz]; o->g1[h][2] = b * GRAD[h][gy] * (d - 1); o->g1[h][3] = 0;
    }
}

void world_init(World *w, int mc, uint64_t seed, int lb)
{
    w->mc = mc; w->lb = lb; w->seed = seed; w->sha = getVoronoiSHA(seed);
    initBiomeNoise(&w->bn, mc);
    setBiomeSeed(&w->bn, seed, lb);
    for (int a = 0; a <= AXES; a++)
    {
        const DoublePerlinNoise *n = &w->bn.climate[a < AXES ? NP[a] : NP_SHIFT];
        for (int i = 0; i < 2 * n->octA.octcnt; i++)
        {
            const PerlinNoise *p = &(i & 1 ? &n->octB : &n->octA)->octaves[i >> 1];
            double f = p->lacunarity * (i & 1 ? 337.0 / 331.0 : 1), amp = p->amplitude * n->amplitude;
            if (a < AXES) octave_init(&w->oct[a][i], p, f, amp * 10000, 0);
            else { octave_init(&w->shx[i], p, f, amp * 4, 0); octave_init(&w->shz[i], p, f, amp * 4, 1); }
        }
        if (a < AXES) w->noct[a] = 2 * n->octA.octcnt;
    }
    w->rest = 0;
    for (int a = 0; a < AXES; a++)
    {
        const DoublePerlinNoise *n = &w->bn.climate[NP[a]];
        w->max[a] = 1;
        for (int i = 0; i < n->octA.octcnt; i++)
        {
            float m = 2 * PERLIN_MAX * 10000 * n->octA.octaves[i].amplitude * n->amplitude;
            w->max[a] += m;
            if (a == C && i >= COARSE) w->rest += m;
        }
    }
}

int cell_biome(const World *w, int x, int y, int z)
{
    return sampleBiomeNoise(&w->bn, NULL, x, y, z, NULL, 0);
}

int block_biome(const World *w, int x, int y, int z)
{
    int x4, y4, z4;
    voronoiAccess3D(w->sha, x, y, z, &x4, &y4, &z4);
    return cell_biome(w, x4, y4, z4);
}

struct Scratch
{
    vf u[VN], v[VN], val[AXES][VN], far[VN];
    vi idx[VN], amb[VN];
    float nodes[NODES * NODES][4] __attribute__((aligned(16)));
    uint8_t st[TAREA];
    short live[VN], some[VN], more[VN], all[VN];
    uint8_t done[VN];
    void *mem;
};

Scratch *scratch_new(void)
{
    char *m = malloc(sizeof(Scratch) + 64);
    Scratch *s = (Scratch *)(((uintptr_t)m + 63) & ~(uintptr_t)63);
    s->mem = m;
    return s;
}

void scratch_free(Scratch *s) { free(s->mem); }

/* adds an octave at every point of a regular grid, X and Z are the columns' and rows' positions */
static void add_grid(const Octave *o, int swap, const double *X, const double *Z, vf *val)
{
    int32_t s0[TILE] __attribute__((aligned(32))), s1[TILE] __attribute__((aligned(32))), at[2 * TILE], n = 0;
    float dxs[TILE] __attribute__((aligned(32)));
    vf dx[VROW], sx[VROW], P[2][VROW], Q[2][VROW];
    float nd[2 * TILE][4] __attribute__((aligned(16)));
    uint8_t lo[2 * TILE], hi[2 * TILE];
    const uint8_t *p = o->p;

    for (int i = 0; i < TILE; i++)
    {
        double x = X[i] * o->f + o->ox, fx = floor(x);
        int ix = (int)fx;
        dxs[i] = (float)(x - fx);
        if (!n || at[n - 1] < ix) at[n++] = ix;
        s0[i] = at[n - 1] == ix ? n - 1 : n - 2;
        if (at[n - 1] < ix + 1) at[n++] = ix + 1;
        s1[i] = s0[i] + 1;
    }
    memcpy(dx, dxs, sizeof dx);
    for (int i = 0; i < VROW; i++) sx[i] = fade(dx[i]);
    if (!swap)
        for (int i = 0; i < n; i++)
        {
            uint8_t a = p[at[i] & 0xff] + o->k;
            lo[i] = p[a]; hi[i] = p[a + 1];
        }

    int have[2] = {INT32_MIN, INT32_MIN};
    for (int j = 0; j < TILE; j++)
    {
        double z = Z[j] * o->f + o->oz, fz = floor(z);
        int iz = (int)fz;
        float dz = (float)(z - fz);
        for (int k = 0; k < 2; k++)
        {
            int l = iz + k, s = l & 1;
            if (have[s] == l) continue;
            have[s] = l;
            uint8_t q = p[l & 0xff];
            for (int i = 0; i < n; i++)
            {
                uint8_t h0, h1;
                if (swap) { uint8_t b = p[(uint8_t)(q + at[i])] + o->k; h0 = p[b]; h1 = p[b + 1]; }
                else { h0 = p[(uint8_t)(lo[i] + l)]; h1 = p[(uint8_t)(hi[i] + l)]; }
                const float *a = o->g0[h0 & 15], *b = o->g1[h1 & 15];
                for (int c = 0; c < 4; c++) nd[i][c] = a[c] + b[c];
            }
            for (int i = 0; i < VROW; i++)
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
        for (int i = 0; i < VROW; i++)
            val[j * VROW + i] += vlerp(tz, P[s][i] + vz * Q[s][i], P[!s][i] + (vz - 1.0f) * Q[!s][i]);
    }
}

/* adds an octave at the shifted cells of a tile, for the vectors in the list */
static void add_shifted(const Octave *o, Scratch *s, int cx, int cz, const short *list, int n, vf *val)
{
    float (*nd)[4] = s->nodes;
    const uint8_t *p = o->p;
    double bx = ((double)cx - PAD) * o->f + o->ox, bz = ((double)cz - PAD) * o->f + o->oz;
    double gx = floor(bx), gz = floor(bz);
    float fx = (float)(bx - gx), fz = (float)(bz - gz), f = (float)o->f;
    int w = (int)(fx + (TILE + 2 * PAD) * f) + 2, h = (int)(fz + (TILE + 2 * PAD) * f) + 2, x0 = (int)gx, z0 = (int)gz;
    uint8_t lo[NODES], hi[NODES];
    for (int i = 0; i < w; i++)
    {
        uint8_t a = p[(x0 + i) & 0xff] + o->k;
        lo[i] = p[a]; hi[i] = p[a + 1];
    }
    for (int j = 0; j < h; j++)
        for (int i = 0; i < w; i++)
        {
            const float *a = o->g0[p[(uint8_t)(lo[i] + z0 + j)] & 15], *b = o->g1[p[(uint8_t)(hi[i] + z0 + j)] & 15];
            for (int c = 0; c < 4; c++) nd[j * w + i][c] = a[c] + b[c];
        }

    vf g[4][3] = {{{0}}};
    int at = -1;
    for (int k = 0; k < n; k++)
    {
        int i = list[k];
        vf x = fx + s->u[i] * f, z = fz + s->v[i] * f;
        vi ix = __builtin_convertvector(x, vi), iz = __builtin_convertvector(z, vi), q = iz * w + ix;
        x -= __builtin_convertvector(ix, vf); z -= __builtin_convertvector(iz, vf);
        int32_t c[VL] __attribute__((aligned(VL * 4)));
        memcpy(c, &q, sizeof c);
        if (any(q != c[0]))
        {
            get_planes(nd, c, g[0]);
            get_planes(nd + 1, c, g[1]);
            get_planes(nd + w, c, g[2]);
            get_planes(nd + w + 1, c, g[3]);
            at = -1;
        }
        else if (at != c[0])
        {
            at = c[0];
            for (int a = 0; a < 3; a++)
            {
                g[0][a] = SPLAT(nd[at][a]); g[1][a] = SPLAT(nd[at + 1][a]);
                g[2][a] = SPLAT(nd[at + w][a]); g[3][a] = SPLAT(nd[at + w + 1][a]);
            }
        }
        vf x1 = x - 1.0f, z1 = z - 1.0f, a = fade(x), b = fade(z);
        val[i] += vlerp(b,
            vlerp(a, g[0][0] * x + g[0][1] * z + g[0][2], g[1][0] * x1 + g[1][1] * z + g[1][2]),
            vlerp(a, g[2][0] * x + g[2][1] * z1 + g[2][2], g[3][0] * x1 + g[3][1] * z1 + g[3][2]));
    }
}

/* the tile being worked on: shifted cells, or a regular grid without the shift for the small scale maps */
typedef struct
{
    const World *w;
    Scratch *s;
    int x0, z0, grid;
    double X[TILE], Z[TILE];
} Tile;

static void add_octaves(const Tile *t, int axis, int from, int to, const short *list, int n)
{
    vf *val = t->s->val[axis];
    if (from == 0) for (int k = 0; k < n; k++) val[list[k]] = (vf){0};
    if (!t->grid)
    {
        for (int i = from; i < to; i++) add_shifted(&t->w->oct[axis][i], t->s, t->x0, t->z0, list, n, val);
        return;
    }
    vf *sum = t->s->u;
    memset(sum, 0, sizeof t->s->u);
    for (int i = from; i < to; i++) add_grid(&t->w->oct[axis][i], 0, t->X, t->Z, sum);
    for (int k = 0; k < n; k++) val[list[k]] += sum[list[k]];
}

static void tile_start(Tile *t, const World *w, Scratch *s, int x0, int z0)
{
    t->w = w; t->s = s; t->x0 = x0; t->z0 = z0; t->grid = 0;
    for (int i = 0; i < TILE; i++) { t->X[i] = (double)x0 + i; t->Z[i] = (double)z0 + i; }
    float col[TILE] __attribute__((aligned(32)));
    vf c[VROW];
    for (int i = 0; i < TILE; i++) col[i] = i + PAD;
    memcpy(c, col, sizeof c);
    for (int i = 0; i < VN; i++) { s->u[i] = c[i % VROW]; s->v[i] = SPLAT((float)(i / VROW + PAD)); }
    for (int i = 0; i < 6; i++)
    {
        add_grid(&w->shx[i], 0, t->X, t->Z, s->u);
        add_grid(&w->shz[i], 1, t->X, t->Z, s->v);
    }
}

/* the terrain spline, once for every different part of it the cells are in */
static vf spline(const Spline *sp, const vf *val, vi mask)
{
    if (sp->len == 1) return SPLAT(((const FixSpline *)sp)->val);
    vf f = val[sp->typ], r = {0};
    vi seg = {0};
    for (int i = 0; i < sp->len; i++) seg -= f > sp->loc[i];
    while (any(mask))
    {
        int l = __builtin_ctz(bits(mask)), i = seg[l];
        vi in = mask & (seg == i);
        vf v;
        if (i == 0 || i == sp->len)
        {
            int j = i ? i - 1 : 0;
            v = spline(sp->val[j], val, in);
            if (sp->der[j] != 0) v += sp->der[j] * (f - sp->loc[j]);
        }
        else
        {
            float d = sp->loc[i] - sp->loc[i - 1];
            vf a = spline(sp->val[i - 1], val, in), b = sp->val[i] == sp->val[i - 1] ? a : spline(sp->val[i], val, in);
            vf k = (f - sp->loc[i - 1]) * (1 / d), dv = b - a;
            v = a + k * dv;
            if (sp->der[i - 1] != 0 || sp->der[i] != 0 || sp->val[i] != sp->val[i - 1])
                v += k * (1.0f - k) * vlerp(k, sp->der[i - 1] * d - dv, dv - sp->der[i] * d);
        }
        r = blend(in, v, r);
        mask &= ~in;
    }
    return r;
}

static inline vf cell_depth(const Tile *t, const Target *g, int i)
{
    const vf *val[AXES];
    for (int a = 0; a < AXES; a++) val[a] = &t->s->val[a][i];
    vf w = *val[W] * 1e-4f, c[4] = {*val[C] * 1e-4f, *val[E] * 1e-4f, (vabs(vabs(w) - 0.6666667f) - 0.33333334f) * -3.0f, w};
    return g->d0 + 10000.0f * spline(t->w->bn.sp, c, (vi){0} - 1);
}

/* the least and the most the spline can be */
static void spline_range(const Spline *sp, float *lo, float *hi)
{
    if (sp->len == 1) { *lo = *hi = ((const FixSpline *)sp)->val; return; }
    float a[12], b[12];
    *lo = 1e9f; *hi = -1e9f;
    for (int i = 0; i < sp->len; i++)
    {
        spline_range(sp->val[i], &a[i], &b[i]);
        /* only splines over the ridges value go on past their ends, and that is between -6 and 1 */
        float x = i == 0 ? -6 : i == sp->len - 1 ? 1 : sp->loc[i];
        float past = sp->der[i] * (x - sp->loc[i]);
        *lo = fminf(*lo, fminf(a[i], a[i] + past)); *hi = fmaxf(*hi, fmaxf(b[i], b[i] + past));
        if (!i) continue;
        if (sp->der[i - 1] == 0 && sp->der[i] == 0) continue;       /* it stays between the two */
        float d = sp->loc[i] - sp->loc[i - 1], up = b[i] - a[i - 1], down = a[i] - b[i - 1], p = sp->der[i - 1] * d, q = -sp->der[i] * d;
        *hi = fmaxf(*hi, fmaxf(b[i], b[i - 1]) + 0.25f * fmaxf(0, fmaxf(p - down, q + up)));
        *lo = fminf(*lo, fminf(a[i], a[i - 1]) + 0.25f * fminf(0, fminf(p - up, q + down)));
    }
}

/* ------------------------------------------------------------------------------------------------------- the target */

/* biomes that bridge across rivers */
static const uint8_t BRIDGE[256] = {
    [plains] = 1,
    [desert] = 1,
    [forest] = 1,
    [dark_forest] = 1,
    [taiga] = 1,
    [snowy_taiga] = 1,
    [snowy_plains] = 1,
    [savanna] = 1,
    [badlands] = 1,
    [wooded_badlands] = 1,
    [beach] = 1,
    [snowy_beach] = 1,
    [stony_shore] = 1,
    [grove] = 1,
    [snowy_slopes] = 1,
};

static inline int crosses(const Target *t, int b)
{
    return t->bridge && (b == t->cross[0] || b == t->cross[1] || b == t->cross[2] || b == t->cross[3]);
}

void target_init(Target *t, const World *world, int biome, int y)
{
    pthread_once(&rules_once, init_rules);
    const Rules *r = &RULES[world->mc >= MC_26_4];
    memset(t, 0, sizeof *t);
    t->r = r; t->biome = biome; t->y = y; t->map = biome < 0; t->leaf = -1;
    t->bridge = biome >= 0 && BRIDGE[biome];
    /* grove/snowy slopes generate these instead of rivers */
    t->cross[0] = t->cross[2] = river; t->cross[1] = t->cross[3] = frozen_river;
    if (biome == grove) { t->cross[2] = snowy_taiga; t->cross[3] = taiga; }
    if (biome == snowy_slopes) { t->cross[2] = snowy_plains; t->cross[3] = ice_spikes; }
    if (biome < 0) t->cross[0] = t->cross[1] = t->cross[2] = t->cross[3] = -1;

    /* a depth of 0 or less is always the surface: the caves' ranges start at 0.2 */
    float lo, hi, by = world->mc >= MC_26_4 ? fminf(320, fmaxf(-64, y * 4.0f)) : y * 4.0f;
    spline_range(world->bn.sp, &lo, &hi);
    t->d0 = 10000 * (0.49625f - by / 128);
    t->depth = t->d0 + 10000 * hi > -NEAR;
    for (int i = 0; i < r->ncave; i++) if (r->cave[i].biome == biome) t->leaf = i;
    if (t->leaf >= 0)
    {   /* the most a cave biome can be ahead of the surface by its depth, and by reaching further in weirdness */
        const Leaf *l = &r->cave[t->leaf];
        for (float d = t->d0 + 10000 * lo - 100; d < t->d0 + 10000 * hi + 200; d += 20)
        {
            float s = fminf(fabsf(d), fabsf(d - 10000)) + 20, c = fmaxf(0, fmaxf(l->dlo - d, d - l->dhi) - 20);
            t->adv = fmaxf(t->adv, s * s - c * c);
        }
        for (int a = 0; a < AXES; a++)
            for (int k = 0; k < 2; k++)
            {
                float far = world->max[a], s = k ? far - r->hi[a] : r->lo[a] + far, c = k ? far - l->hi[a] : l->lo[a] + far;
                if (c < s) t->adv += s * s - c * c;
            }
        return;
    }

    /* what every combination of bands is: a biome for a map, or 2 for the biome, 1 for a cell it bridges, 0 for the rest */
    int n[AXES], total = 1;
    for (int a = 0; a < AXES; a++) total *= n[a] = r->ne[a] + 1;
    int low = 0, zero = 0, high = 0;
    for (int k = 0; k < r->ne[W]; k++) { low += r->e[W][k] < -500; zero += r->e[W][k] < 0; high += r->e[W][k] <= 500; }
    uint8_t *st = malloc(total);
    int need[AXES][16] = {{0}};
    float mass[AXES] = {0};
    for (int i = 0; i < total; i++)
    {
        int b = r->lut[i], k = i / n[C] % n[W];
        st[i] = t->map ? b : b == biome ? 2 : 0;
        if (crosses(t, b) && k > low && k < high)
            if (r->lut[i + ((k <= zero ? low : high) - k) * n[C]] == biome) st[i] = 1;
    }
    /* keep the edges that change something */
    int step[AXES] = {[C] = 1, [W] = n[C]};
    step[E] = step[W] * n[W]; step[H] = step[E] * n[E]; step[T] = step[H] * n[H];
    uint8_t has[AXES][16] = {{0}};
    for (int i = 0; i < total; i++)
        for (int a = 0; a < AXES; a++)
        {
            int k = i / step[a] % n[a];
            if (k && st[i] != st[i - step[a]]) need[a][k - 1] = 1;
            if (st[i]) has[a][k] = 1;
        }
    /* and take the values that rule out the most for their price first, continentalness last */
    float price[AXES];
    for (int a = 0; a < AXES; a++)
    {
        for (int k = 0; k < n[a]; k++)
            if (has[a][k])
            {
                float x0 = k ? r->e[a][k - 1] : -1e9f, x1 = k < r->ne[a] ? r->e[a][k] : 1e9f;
                mass[a] += 0.5f * (erff(x1 / 4700) - erff(x0 / 4700));
            }
        price[a] = AMOUNT[a] / fmaxf(1e-6f, 1 - mass[a]);
        for (int k = 0; k < r->ne[a]; k++) if (need[a][k]) t->e[a][t->ne[a]++] = r->e[a][k];
    }
    for (int a = 0; a < AXES; a++)
    {
        if (a == C || !t->ne[a]) continue;
        int i = t->n++;
        while (i && price[t->ax[i - 1]] > price[a]) { t->ax[i] = t->ax[i - 1]; i--; }
        t->ax[i] = a;
    }

    int rows = 1, pos[AXES] = {0}, first[AXES][16];
    for (int i = 0; i < t->n; i++) rows *= t->ne[t->ax[i]] + 1;
    if (rows > BANDS || r->ne[C] > 7) { fprintf(stderr, "too many climate ranges, raise BANDS\n"); exit(1); }
    for (int a = 0; a < AXES; a++)
    {
        int m = 0;
        first[a][m++] = 0;
        for (int k = 0; k < r->ne[a]; k++) if (need[a][k]) first[a][m++] = k + 1;
    }
    for (int i = 0; i < rows; i++)
    {
        int q = i;
        for (int k = t->n - 1; k >= 0; k--) { pos[t->ax[k]] = q % (t->ne[t->ax[k]] + 1); q /= t->ne[t->ax[k]] + 1; }
        int base = 0, vary = 0;
        for (int a = 0; a < AXES; a++) if (a != C) base += first[a][pos[a]] * step[a];
        for (int k = 0; k <= t->ne[C]; k++)
        {
            uint8_t v = st[base + first[C][k]];
            t->row[i] |= (uint64_t)v << (8 * k);
            if (v) for (int s = 0, m = rows; s < t->n && s < 3; s++) { m /= t->ne[t->ax[s]] + 1; t->alive[s][i / m] = 1; }
            if (k && v != (uint8_t)t->row[i]) vary = 1;
        }
        t->kind[i] = vary ? 255 : (uint8_t)t->row[i];
    }
    free(st);
}

/* ---------------------------------------------------------------------------------------------------- cell by cell */

static int exact_state(const World *w, const Target *t, int x, int z)
{
    int64_t np[6];
    sampleBiomeNoise(&w->bn, np, x, t->y, z, NULL, SAMPLE_NO_BIOME);
    int b = climateToBiome(w->mc, (const uint64_t *)np, NULL);
    if (b == t->biome) return 2;
    /* rivers generate where weirdness is within 0.05 of 0, this decides what would generate if the river didn't exist */
    if (!crosses(t, b) || np[5] > 500 || np[5] < -500) return 0;
    np[5] = np[5] >= 0 ? 501 : -501;
    return climateToBiome(w->mc, (const uint64_t *)np, NULL) == t->biome;
}

void tile_patch_exact(const World *w, const Target *t, int tx, int tz, uint64_t count[TILE], uint64_t pass[TILE])
{
    for (int j = 0; j < TILE; j++)
    {
        count[j] = pass[j] = 0;
        for (int i = 0; i < TILE; i++)
        {
            int st = exact_state(w, t, tx * TILE + i, tz * TILE + j);
            count[j] |= (uint64_t)(st == 2) << i;
            pass[j] |= (uint64_t)(st != 0) << i;
        }
    }
}

/* The biome of one pixel of a map, looked up alone like the cells that are counted. (genBiomes in cubiomes keeps the last
   biome at scales over 1:4, so there the pixel before decides when two biomes are exactly equally near) */
static int exact_pixel(const Tile *t, const Target *g, int step, int i)
{
    return sampleBiomeNoise(&t->w->bn, NULL, (int)t->X[i & TMASK], g->y, (int)t->Z[i >> TBITS], NULL, step > 1 ? SAMPLE_NO_SHIFT : 0);
}

/* ---------------------------------------------------------------------------------------------------- tile by tile */

/* which range of one value the cells are in, and which cells are too close to an edge to tell */
static inline vi band(vf x, const float *e, int n, vi *amb)
{
    vi b = {0}, a = {0};
    for (int k = 0; k < n; k++)
    {
        b -= x >= e[k];
        a |= vabs(x - e[k]) < NEAR;
    }
    *amb |= a;
    return b;
}

static inline vf outside(vf x, float lo, float hi) { return vmax(vmax(x - hi, lo - x), (vf){0}); }

/* Below the surface the closest biome wins: the surface biome at depth 0 or 1, or one of the caves. who is a cave or -1
   for the surface. Returns the cells it wins, and in amb those that are too close to tell */
static vi contest(const Tile *t, const Target *g, int who, vf d, const vf *weird, int i, vi *amb)
{
    const Rules *r = g->r;
    const float slack = 6.0f;                       /* twice what a distance can be off by: 2 units for the ends of the ranges, 1 for the error */
    vf D[9], S[9];                                  /* the distance squared, and the sum of its parts */
    vf s = vmin(vabs(d), vabs(d - 10000.0f));
    D[0] = s * s; S[0] = s;
    for (int k = 0; k < r->ncave; k++)
    {
        s = outside(d, r->cave[k].dlo, r->cave[k].dhi);
        D[k + 1] = s * s; S[k + 1] = s;
    }
    for (int a = 0; a < AXES; a++)
    {
        if (!r->cave_axis[a]) continue;
        vf x = a == W ? *weird : t->s->val[a][i];
        s = outside(x, r->lo[a], r->hi[a]);
        D[0] += s * s; S[0] += s;
        for (int k = 0; k < r->ncave; k++)
        {
            s = outside(x, r->cave[k].lo[a], r->cave[k].hi[a]);
            D[k + 1] += s * s; S[k + 1] += s;
        }
    }
    vi win = (vi){0} - 1, lose = {0};
    for (int k = 0; k <= r->ncave; k++)
    {
        if (k == who + 1) continue;
        vf m = slack * (S[k] + S[who + 1]) + 110.0f + 1e-6f * (D[k] + D[who + 1]);
        vi w = D[who + 1] + m < D[k], l = D[k] + m < D[who + 1];
        if (k && who >= 0 && (r->beats[who][k - 1] || r->beats[k - 1][who]))
        {   /* two overlapping caves are equally near all through the shared part */
            const Leaf *p = &r->cave[who], *q = &r->cave[k - 1];
            vi in = (vi){0} - 1;
            for (int a = 0; a < AXES; a++)
            {
                vf x = a == W ? *weird : t->s->val[a][i];
                if (p->lo[a] != q->lo[a]) in &= x > fmaxf(p->lo[a], q->lo[a]) + 3.0f;
                if (p->hi[a] != q->hi[a]) in &= x < fminf(p->hi[a], q->hi[a]) - 3.0f;
            }
            if (r->beats[who][k - 1]) w |= in; else l |= in;
        }
        win &= w; lose |= l;
    }
    *amb |= ~(win | lose);
    return win;
}

static void fill_values(const Tile *t, const Target *g, const short *list, int n, unsigned have)
{
    for (int a = 0; a < AXES; a++)
        if (!(have >> a & 1) && (g->r->cave_axis[a] || a == C || a == E || a == W)) add_octaves(t, a, 0, t->w->noct[a], list, n);
}

/* the states of a tile when a cave biome is measured */
static void tile_cave(const Tile *t, const Target *g)
{
    Scratch *s = t->s;
    const Rules *r = g->r;
    const Leaf *l = &r->cave[g->leaf];
    short *live = s->live;
    int n = 0;
    unsigned have = 0;
    for (int i = 0; i < VN; i++) { live[n++] = i; s->far[i] = (vf){0}; s->amb[i] = (vi){0}; }
    const float most = g->adv * 1.0001f + 400000;

    /* the values it is picky about first, continentalness as far as the coarse octaves go */
    static const int ORDER[AXES] = {T, H, E, W, C};
    for (int k = 0; k < AXES; k++)
    {
        int a = ORDER[k];
        if (l->lo[a] <= r->lo[a] && l->hi[a] >= r->hi[a]) continue;
        int to = a == C ? 2 * COARSE : t->w->noct[a], m = 0;
        float rest = a == C ? t->w->rest : 0;
        add_octaves(t, a, 0, to, live, n);
        for (int j = 0; j < n; j++)
        {
            int i = live[j];
            vf o = outside(s->val[a][i], l->lo[a] - rest, l->hi[a] + rest), q = outside(s->val[a][i], r->lo[a] + rest, r->hi[a] - rest);
            /* How much further away it is than the surface so far, at least. The surface's part counts: past the end of
               both, like at a continentalness over 1, the cave can be far away and still be the closest */
            s->far[i] += o * o - q * q;
            if (any(s->far[i] <= most)) live[m++] = i;
        }
        n = m;
        if (a == C) add_octaves(t, C, to, t->w->noct[C], live, n);
        have |= 1u << a;
    }
    fill_values(t, g, live, n, have);
    for (int j = 0; j < n; j++)
    {
        int i = live[j];
        vi win = contest(t, g, g->leaf, cell_depth(t, g, i), &s->val[W][i], i, &s->amb[i]);
        unsigned b = bits(win), a = bits(s->amb[i]);
        for (int k = 0; k < VL; k++) s->st[i * VL + k] = a >> k & 1 ? 255 : b >> k & 1 ? 2 : 0;
    }
}

/* the states of a tile when a surface biome is measured, or its biomes for a map. 255 where cubiomes has to decide */
static void tile_surface(const Tile *t, const Target *g)
{
    Scratch *s = t->s;
    const World *w = t->w;
    short *live = s->live, *some = s->some, *more = s->more;
    int n = VN, m, nmore = 0;
    unsigned have = 0;
    for (int i = 0; i < VN; i++) { live[i] = i; s->idx[i] = (vi){0}; s->amb[i] = (vi){0}; }

    for (int k = 0; k < g->n; k++)
    {
        int a = g->ax[k];
        add_octaves(t, a, 0, w->noct[a], live, n);
        have |= 1u << a;
        m = 0;
        for (int j = 0; j < n; j++)
        {
            int i = live[j];
            vi b = band(s->val[a][i], g->e[a], g->ne[a], &s->amb[i]);
            s->idx[i] = s->idx[i] * (g->ne[a] + 1) + b;
            if (k < 3 && !g->map)
            {
                int32_t x[VL];
                memcpy(x, &s->idx[i], sizeof x);
                int on = any(s->amb[i]);
                for (int v = 0; v < VL; v++) on |= g->alive[k][x[v]];
                if (!on) continue;
            }
            live[m++] = i;
        }
        n = m;
    }

    /* continentalness where it makes a difference */
    m = 0;
    for (int j = 0; j < n; j++)
    {
        int i = live[j], on = 0;
        int32_t x[VL];
        memcpy(x, &s->idx[i], sizeof x);
        unsigned a = bits(s->amb[i]);
        for (int v = 0; v < VL; v++)
        {
            int c = g->kind[x[v]];
            if (a >> v & 1) c = 255;
            else on |= c == 255;
            s->st[i * VL + v] = c;
        }
        if (on) some[m++] = i;
    }
    if (m) add_octaves(t, C, 0, 2 * COARSE, some, m);
    for (int j = 0; j < m; j++)
    {
        int i = some[j], open = 0;
        vi lo = {0}, hi = {0};
        for (int k = 0; k < g->ne[C]; k++)
        {
            lo -= s->val[C][i] - (w->rest + NEAR) >= g->e[C][k];
            hi -= s->val[C][i] + (w->rest + NEAR) >= g->e[C][k];
        }
        int32_t x[VL], b0[VL], b1[VL];
        memcpy(x, &s->idx[i], sizeof x); memcpy(b0, &lo, sizeof b0); memcpy(b1, &hi, sizeof b1);
        unsigned a = bits(s->amb[i]);
        for (int v = 0; v < VL; v++)
        {
            if (g->kind[x[v]] != 255 || a >> v & 1) continue;
            uint64_t q = g->row[x[v]] >> (8 * b0[v]);
            int c = q & 0xff;
            for (int k = b0[v]; k < b1[v]; k++) { q >>= 8; if ((int)(q & 0xff) != c) c = 255; }
            s->st[i * VL + v] = c;
            open |= c == 255;
        }
        if (open) more[nmore++] = i;
    }
    if (nmore) add_octaves(t, C, 2 * COARSE, w->noct[C], more, nmore);
    for (int j = 0; j < nmore; j++)
    {
        int i = more[j];
        vi amb = {0}, b = band(s->val[C][i], g->e[C], g->ne[C], &amb);
        int32_t x[VL], c[VL];
        memcpy(x, &s->idx[i], sizeof x); memcpy(c, &b, sizeof c);
        unsigned a = bits(s->amb[i]), a1 = bits(amb);
        for (int v = 0; v < VL; v++)
            if (s->st[i * VL + v] == 255 && !(a >> v & 1) && !(a1 >> v & 1)) s->st[i * VL + v] = g->row[x[v]] >> (8 * c[v]) & 0xff;
    }
    if (!g->depth) return;

    /* and whether a cave is closer than the surface */
    uint8_t *done = s->done;
    memset(done, 0, VN);
    for (int j = 0; j < nmore; j++) done[more[j]] = 2;
    for (int j = 0; j < m; j++) if (!done[some[j]]) done[some[j]] = 1;
    int k0 = 0, k1 = 0, kn = 0;
    short *none = some, *half = more, *all = s->all;
    for (int j = 0; j < n; j++)
    {
        int i = live[j], on = g->map;
        for (int v = 0; v < VL; v++) on |= s->st[i * VL + v] == 1 || s->st[i * VL + v] == 2;
        if (!on) continue;
        all[kn++] = i;
        if (done[i] == 0) none[k0++] = i;
        if (done[i] == 1) half[k1++] = i;
    }
    if (k0) add_octaves(t, C, 0, w->noct[C], none, k0);
    if (k1) add_octaves(t, C, 2 * COARSE, w->noct[C], half, k1);
    fill_values(t, g, all, kn, have | 1u << C);
    for (int j = 0; j < kn; j++)
    {
        int i = all[j];
        vf d = cell_depth(t, g, i), x = s->val[W][i];
        vi amb = {0}, win = contest(t, g, -1, d, &x, i, &amb);
        uint8_t *st = s->st + i * VL;
        if (g->map)
        {
            unsigned ws = bits(win), left = ~ws & ((1u << VL) - 1);
            int c[VL];
            for (int v = 0; v < VL; v++) c[v] = ws >> v & 1 ? st[v] : 255;
            for (int k = 0; left && k < g->r->ncave; k++)
            {
                vi a = {0};
                unsigned b = bits(contest(t, g, k, d, &x, i, &a));
                for (int v = 0; v < VL; v++) if (b >> v & 1) { c[v] = g->r->cave[k].biome; left &= ~(1u << v); }
            }
            for (int v = 0; v < VL; v++) st[v] = c[v];
            continue;
        }
        unsigned bridged = 0;
        for (int v = 0; v < VL; v++) bridged |= (unsigned)(st[v] == 1) << v;
        unsigned b = bits(win), a = bits(amb);
        if (bridged)
        {   /* a bridged cell has to be on the surface as the river it is, and as what would be there without it */
            vf y = blend(x > 0.0f, SPLAT(501.0f), SPLAT(-501.0f));
            vi amb2 = {0};
            unsigned b2 = bits(contest(t, g, -1, d, &y, i, &amb2)), a2 = bits(amb2);
            a |= a2 & bridged; b &= b2 | ~bridged;
        }
        for (int v = 0; v < VL; v++)
            if (st[v] != 255) st[v] = !st[v] ? 0 : a >> v & 1 ? 255 : b >> v & 1 ? st[v] : 0;
    }
}

void tile_patch(const World *w, const Target *g, Scratch *s, int tx, int tz, uint64_t count[TILE], uint64_t pass[TILE])
{
    Tile t;
    memset(s->st, 0, sizeof s->st);
    tile_start(&t, w, s, tx * TILE, tz * TILE);
    if (g->leaf >= 0) tile_cave(&t, g); else tile_surface(&t, g);
    for (int j = 0; j < TILE; j++)
    {
        uint64_t c = 0, p = 0;
        for (int k = 0; k < TILE; k += 8)
        {
            uint64_t x;
            memcpy(&x, s->st + j * TILE + k, 8);
            if (!x) continue;
            for (int i = 0; i < 8; i++)
            {
                int st = x >> (8 * i) & 0xff;
                if (st == 255) st = exact_state(w, g, tx * TILE + k + i, tz * TILE + j);
                c |= (uint64_t)(st == 2) << (k + i);
                p |= (uint64_t)(st != 0) << (k + i);
            }
        }
        count[j] = c; pass[j] = p;
    }
}

void tile_biomes(const World *w, const Target *g, Scratch *s, int x0, int z0, int step, uint8_t out[TAREA])
{
    Tile t;
    t.w = w; t.s = s; t.grid = step > 1;
    if (step > 1) for (int i = 0; i < TILE; i++) { t.X[i] = x0 + i * step; t.Z[i] = z0 + i * step; }
    else tile_start(&t, w, s, x0, z0);
    tile_surface(&t, g);
    for (int i = 0; i < TAREA; i++)
    {
        int b = s->st[i];
        out[i] = b == 255 ? exact_pixel(&t, g, step, i) : b;
    }
}
