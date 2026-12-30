/* fast.c: the biomes of whole tiles of 64 x 64 cells, the same as cubiomes gives cell by cell but many times faster.
   This file has what has to be known about a world and about the biome to look for. tile.c has the calculation. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <pthread.h>
#include "tile.h"
#include "tables/btree264.h"

/* for a Perlin noise of amplitude 1: the most it can be, its largest slope along an axis, and the most it can be off by
   rounding, in 2^-24, for a place that is given, in cubiomes and in tile.c. check.c finds these numbers again */
#define PERLIN_MAX 1.0364f
#define SLOPE_MAX 3.751
#define BEND_MAX 12.04      /* how fast the slope changes */
#define GAME_OFF 95
#define OURS_OFF 28
/* and by rounding in the polynomials of tile.c, for each kind of them, see Fit */
#define FIT_OFF_8 100
#define FIT_OFF_4 560
#define FIT_OFF_FINE 3900

static const int NP[AXES] = {0, 1, 2, 3, 5};                /* the climate values' places in cubiomes' order */
static const int AMOUNT[AXES] = {4, 4, 18, 8, 6};           /* and how many noises each one is */

/* ------------------------------------------------------------------------------------------------- the biome's climate */

Rules RULES;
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

static void build_rules(Rules *r, const uint64_t *nodes, int n, const int32_t (*param)[2])
{
    uint8_t used[AXES][256] = {{0}};            /* the climate ranges of the surface biomes */
    for (int i = 0; i < n; i++)
    {
        if (nodes[i] >> 56 != 0xff) continue;
        const int32_t *d = param[nodes[i] >> 32 & 0xff];
        if (d[0] != d[1] || d[0] % 10000) continue;     /* the surface is at the depths 0 and 1, everything else is a cave */
        for (int a = 0; a < AXES; a++) used[a][nodes[i] >> (8 * NP[a]) & 0xff] = 1;
    }
    for (int a = 0; a < AXES; a++)
    {
        int32_t e[2 * 256 + 3];
        int m = 0;
        for (int i = 0; i < 256; i++) if (used[a][i]) { e[m++] = param[i][0]; e[m++] = param[i][1]; }
        if (a == W) { e[m++] = -500; e[m++] = 0; e[m++] = 501; }    /* for the bridges */
        qsort(e, m, sizeof(int32_t), cmp_int);
        r->lo[a] = e[0]; r->hi[a] = e[m - 1]; r->ne[a] = 0;
        for (int i = 0; i < m; i++)
            if (e[i] != r->lo[a] && e[i] != r->hi[a] && e[i] != e[i - 1]) r->e[a][r->ne[a]++] = e[i];
    }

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
            memset(&r->lut[lut_index(r, t, h, ei, w, lo[C])], nodes[i] >> 48 & 0xff, hi[C] - lo[C] + 1);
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
        l->lo[D] = d[0]; l->hi[D] = d[1]; l->biome = nodes[i] >> 48 & 0xff;
    }
    for (int i = 0; i <= r->ncave; i++)
        for (int j = 0; j <= r->ncave; j++)
        {
            Pair *p = &r->pair[i][j];
            const Leaf *u = i ? &r->cave[i - 1] : NULL, *v = j ? &r->cave[j - 1] : NULL;
            for (int a = 0; a < AXES; a++)
            {
                Side s = { a, u ? u->lo[a] : r->lo[a], u ? u->hi[a] : r->hi[a], v ? v->lo[a] : r->lo[a], v ? v->hi[a] : r->hi[a] };
                s.from = fmaxf(s.l0, s.l1); s.to = fminf(s.h0, s.h1);
                if (s.l0 != s.l1 || s.h0 != s.h1) { p->side[p->n++] = s; p->axes |= 1 << a; }
            }
            if (!i && j && v->lo[D] < v->hi[D]) p->peak = -25e6f;
            if (!j && i && u->lo[D] < u->hi[D]) p->peak = 25e6f;
        }
}

/* ------------------------------------------------------------------------------------------------------- the terrain */

/* the ridges value at a weirdness of 0 is -1, at 2/3 it is 1, at 4/3 -1 again and it can go on down to this */
#define RIDGES_MIN -8.0
#define VALLEY_MAX 0.42     /* the highest terrain where the ridges are not over -0.75 */

/* piece i of a spline over the ridges, as the coefficients for powers of the distance from x0 */
static int ridge_piece(const Spline *sp, double mid, double x0, double c[7])
{
    memset(c, 0, 7 * sizeof(double));
    if (sp->len == 1) { c[0] = ((const FixSpline *)sp)->val; return 0; }
    int i = 0;
    while (i < sp->len && sp->loc[i] < mid) i++;
    if (i == 0 || i == sp->len)
    {
        i -= i > 0;
        int deg = ridge_piece(sp->val[i], mid, x0, c);
        c[0] += sp->der[i] * (x0 - sp->loc[i]); c[1] += sp->der[i];
        return deg > 1 ? deg : 1;
    }
    /* with k from 0 to 1 between the points it is a (1 - S) + b S + k (1 - k) ((1 - k) m0 - k m1), S = k^2 (3 - 2 k) */
    double a[7], b[7], w = sp->loc[i] - sp->loc[i - 1], k = (x0 - sp->loc[i - 1]) / w, m0 = sp->der[i - 1] * w, m1 = sp->der[i] * w;
    int da = ridge_piece(sp->val[i - 1], mid, x0, a), db = ridge_piece(sp->val[i], mid, x0, b), deg = (da > db ? da : db) + 3;
    /* in powers of d = (x - x0) / w, so k + d instead of k */
    double S[4] = {k * k * (3 - 2 * k), 6 * k * (1 - k), 3 - 6 * k, -2};
    double q3 = m0 + m1, q2 = -2 * m0 - m1, q1 = m0;      /* the rest is q1 k + q2 k^2 + q3 k^3 */
    double Q[4] = {k * (q1 + k * (q2 + k * q3)), q1 + k * (2 * q2 + 3 * k * q3), q2 + 3 * k * q3, q3};
    for (int n = 0; n < 4; n++)
    {
        double p = pow(w, -n);
        for (int m = 0; m + n < 7; m++) c[m + n] += p * S[n] * (b[m] - a[m]);
        c[n] += p * Q[n];
    }
    for (int m = 0; m < 7; m++) c[m] += a[m];
    return deg;
}

static double poly_at(const double *c, int deg, double x)
{
    double y = 0;
    for (int m = deg; m >= 0; m--) y = y * x + c[m];
    return y;
}

static int curve_init(Terrain *t, const Spline *sp)
{
    enum { STEPS = 32 };
    Curve *v = &t->curve[t->ncurve];
    memset(v, 0, sizeof *v);
    int way = 0;                /* where it went last, 1 is up and -1 down */
    double last = RIDGES_MIN;   /* the place where that was seen, or further if it has been level since then */
    for (int i = 0; i <= RIDGES; i++)
    {
        double x0 = t->at[i ? i - 1 : 0], x1 = i < RIDGES ? t->at[i] : x0, from = i ? x0 : RIDGES_MIN, c[7], d[6];
        int deg = ridge_piece(sp, i == 0 ? x0 - 1 : i == RIDGES ? x0 + 1 : (x0 + x1) / 2, x0, c);
        if (deg > v->deg) v->deg = deg;
        for (int m = 0; m < 7; m++) v->c[i][m] = c[m];
        if (i == RIDGES) break;     /* there are no ridges over 1 */
        for (int m = 0; m < 6; m++) d[m] = (m + 1) * c[m + 1];
        /* Finds the places where it turns around. If this misses two that are close together it only gets back less
           than 1e-5 between them, and that is part of the rounding in find_depth */
        for (int k = 0; k <= STEPS; k++)
        {
            double at = from + (x1 - from) * k / STEPS, slope = poly_at(d, 5, at - x0);
            int now = slope > 1e-6 ? 1 : slope < -1e-6 ? -1 : 0;
            if (now && way && now != way)
            {
                double l = last, r = at;
                for (int n = 0; n < 40 && l >= from; n++)
                {
                    double m = (l + r) / 2;
                    if (poly_at(d, 5, m - x0) * now > 0) r = m; else l = m;
                }
                if (v->turns == 6) { fprintf(stderr, "too many turns in the terrain\n"); exit(1); }
                v->turn[v->turns][0] = l; v->turn[v->turns++][1] = poly_at(c, 6, (l > from ? l : from) - x0);
            }
            if (now) way = now;
            last = at;
        }
        double y = poly_at(c, 6, from - x0), z = poly_at(c, 6, x1 - x0);
        t->hi = fmaxf(t->hi, y > z ? y : z);
    }
    for (int k = 0; k < v->turns; k++) t->hi = fmaxf(t->hi, v->turn[k][1]);
    for (int i = 0; i < t->ncurve; i++) if (!memcmp(v, &t->curve[i], sizeof *v)) return i;
    return t->ncurve++;
}

static void knots_init(Knots *k, const Spline *sp)
{
    k->n = sp->len;
    for (int i = 0; i < PLACES; i++) k->at[i] = i >= k->n ? FAR : sp->len > 1 ? sp->loc[i % 12] : 0;
}

static int cmp_float(const void *a, const void *b)
{
    float x = *(const float *)a, y = *(const float *)b;
    return (x > y) - (x < y);
}

static void terrain_init(Terrain *t)
{
    BiomeNoise *bn = malloc(sizeof *bn);
    initBiomeNoise(bn, VERSION);
    t->hi = -FAR;
    for (int i = 0; i < PLACES; i++) t->at[i] = FAR;
    const Spline *sp = bn->sp;
    int bad = sp->typ != SP_CONTINENTALNESS, n = 0;
    float at[12 * 42];
    for (int i = 0; i < bn->ss.len; i++)
        for (int k = 0; bn->ss.stack[i].typ == SP_RIDGES && k < bn->ss.stack[i].len; k++) at[n++] = bn->ss.stack[i].loc[k];
    qsort(at, n, sizeof(float), cmp_float);
    for (int i = 0, k = 0; i < n; i++)
    {
        if (i && at[i] == at[i - 1]) continue;
        if (k == RIDGES) { bad = 1; break; }
        t->at[k++] = at[i];
    }
    knots_init(&t->c, sp);
    for (int i = 0; i < sp->len; i++)
    {
        const Spline *e = sp->val[i];
        bad |= sp->der[i] != 0;
        t->c.of[i] = i;
        if (i && e == sp->val[i - 1]) { t->c.of[i] = t->c.of[i - 1]; continue; }
        knots_init(&t->e[i], e);
        for (int k = 0; k < e->len; k++) t->e[i].of[k] = curve_init(t, e->len > 1 ? e->val[k] : e);
        if (e->len == 1) continue;
        bad |= e->typ != SP_EROSION;
        for (int k = 0; k < e->len; k++) bad |= e->der[k] != 0 || (e->val[k]->len > 1 && e->val[k]->typ != SP_RIDGES);
    }
    if (bad) { fprintf(stderr, "the terrain spline has another form\n"); exit(1); }
    free(bn);
}

static void init_rules(void)
{
    terrain_init(&RULES.land);
    build_rules(&RULES, btree264_nodes, sizeof(btree264_nodes) / sizeof(uint64_t), btree264_param);
}

/* ------------------------------------------------------------------------------------------------------- the noises */

static const int8_t GRAD[16][3] = {
    {1, 1, 0}, {-1, 1, 0}, {1, -1, 0}, {-1, -1, 0}, {1, 0, 1}, {-1, 0, 1}, {1, 0, -1}, {-1, 0, -1},
    {0, 1, 1}, {0, -1, 1}, {0, 1, -1}, {0, -1, -1}, {1, 1, 0}, {0, -1, 1}, {-1, 1, 0}, {0, -1, -1},
};

/* the planes above and below a lattice point for every gradient, for the noise at (x, 0, z), or at (z, x, 0) if swap */
static void planes(const PerlinNoise *p, double amp, int swap, int *k, float g0[16][4], float g1[16][4])
{
    double y = swap ? p->c : p->b, i = floor(y), d = y - i, t = d * d * d * (d * (d * 6 - 15) + 10);
    int gx = swap ? 1 : 0, gy = swap ? 2 : 1, gz = swap ? 0 : 2;
    *k = (int)i & 0xff;
    for (int h = 0; h < 16; h++)
    {
        double a = amp * (1 - t), b = amp * t;
        g0[h][0] = a * GRAD[h][gx]; g0[h][1] = a * GRAD[h][gz]; g0[h][2] = a * GRAD[h][gy] * d; g0[h][3] = 0;
        g1[h][0] = b * GRAD[h][gx]; g1[h][1] = b * GRAD[h][gz]; g1[h][2] = b * GRAD[h][gy] * (d - 1); g1[h][3] = 0;
    }
}

static void octave_init(Octave *o, const PerlinNoise *p, double f, double amp)
{
    planes(p, amp, 0, &o->k, o->g0, o->g1);
    o->p = p->d; o->f = f; o->ox = p->a; o->oz = p->c; o->amp = amp;
    for (int i = 0; i < 256 + 32; i++) o->q[i] = (p->d[i & 0xff] & 15) * sizeof o->g0[0];
}

/* The lattice point x y z has the gradient p[p[p[x] + y] + z]. Without swap the lines go along z, so everything but the
   last step only depends on the line. With swap they go along the middle one, and the last one is the same everywhere */
static void shift_init(Shift *o, const PerlinNoise *p, double f, double amp, int swap)
{
    int k, across = swap ? 1 : 0;
    float g[2][16][4];
    planes(p, amp, swap, &k, g[0], g[1]);
    o->f = f; o->line = p->a; o->run = swap ? p->b : p->c;
    for (int i = 0; i < 256; i++)
    {
        uint8_t a = p->d[i] + k;
        o->at[0][i] = swap ? p->d[i] : p->d[a]; o->at[1][i] = swap ? p->d[i] : p->d[a + 1];
    }
    for (int i = 0; i < 256 + 8; i++)
    {
        uint8_t a = p->d[i & 0xff] + k;
        const float *u = g[0][(swap ? p->d[a] : p->d[i & 0xff]) & 15], *v = g[1][(swap ? p->d[a + 1] : p->d[i & 0xff]) & 15];
        const int at[3] = {!across, across, 2};
        for (int c = 0; c < 3; c++) { o->t[0][c][i] = u[at[c]]; o->t[1][c][i] = v[at[c]]; }
    }
}

void world_init(World *w, uint64_t seed, int lb)
{
    w->lb = lb; w->seed = seed; w->sha = getVoronoiSHA(seed);
    initBiomeNoise(&w->bn, VERSION);
    setBiomeSeed(&w->bn, seed, lb);
    for (int a = 0; a <= AXES; a++)
    {
        const DoublePerlinNoise *n = &w->bn.climate[a < AXES ? NP[a] : NP_SHIFT];
        for (int i = 0; i < 2 * n->octA.octcnt; i++)
        {
            const PerlinNoise *p = &(i & 1 ? &n->octB : &n->octA)->octaves[i >> 1];
            double f = p->lacunarity * (i & 1 ? 337.0 / 331.0 : 1), amp = p->amplitude * n->amplitude;
            if (a < AXES) octave_init(&w->oct[a][i], p, f, amp * 10000);
            else { shift_init(&w->shx[i], p, f, amp * 4, 0); shift_init(&w->shz[i], p, f, amp * 4, 1); }
        }
        if (a == AXES) break;
        int cnt = w->noct[a] = 2 * n->octA.octcnt;
        w->rest[a][cnt] = 0;
        for (int i = cnt - 2; i >= 0; i -= 2)
            w->rest[a][i] = w->rest[a][i + 1] = w->rest[a][i + 2] + 2 * PERLIN_MAX * 10000 * n->octA.octaves[i >> 1].amplitude * n->amplitude;
        /* Rounding. An operation in single precision changes its result by at most u times that. What the calculations in
           cubiomes and in tile.c add up to is at most (all to first order, and with some room for the rest):

           near: between a value from cubiomes and the sum of all its octaves in tile.c, for amplitudes with a sum of sum
           - the noises: GAME_OFF u and OURS_OFF u of the amplitude, and 3 u for the amplitude and the products in cubiomes
           - adding up n of them, in both: every sum is at most PERLIN_MAX * sum, so 2.1 n u of that
           - the place, that is a number of lattice cells from the first lattice point of the block's surroundings: a cell
             is at most 3.5 + 9.7 cells from the middle of its block, so that is at most 26.4 f + 1. This has gone through
             3 products and sums of a part up to 13.2 f, one of 13.2 f + 1, and the last one of all: less than 80 f + 2,
             and another 4 for the doubles before that and for the place in cubiomes (for coordinates up to 2^31).
             That counts SLOPE_MAX times in both directions, so 46 sum + 601 slope, where slope is the sum of f times amplitude
           - the shift: it is calculated in the same way, both times, so for shift cells at most that is 98 + 28 + 2 * 6.2
             for its six noises and 7.5 * 3 for the places on its lattice, 161 in all. It moves the place in both
             directions, 2 * 3.751 * 161 = 1208 times slope and shift
           - comparing it: 4 for adding an error to it and similar things
           slack: the same for polynomials, with the rounding in those for the octaves that are in them */
        const double u = 1 / 16777216.;
        double sum = 0, slope = 0, shift = 0, upto[20] = {0};
        for (int i = 0; i < cnt; i++) { sum += w->oct[a][i].amp; slope += w->oct[a][i].amp * w->oct[a][i].f; upto[i + 1] = sum; }
        for (int i = 0; i < 2 * w->bn.climate[NP_SHIFT].octA.octcnt; i++) shift += 4 * w->bn.climate[NP_SHIFT].amplitude * w->bn.climate[NP_SHIFT].octA.octaves[i >> 1].amplitude;
        w->near[a] = u * (sum * (GAME_OFF + OURS_OFF + 3 + 46 + 4 + 2.1 * cnt) + slope * (601 + 1220 * shift));
        for (int k = 0; k < 3; k++)
        {
            Fit *q = &w->fit[k][a];
            q->coarse = q->end = 0; q->h = 8;
            for (int i = 0; i < cnt; i += 2)
            {   /* the length of a lattice cell decides whether it is good enough, and how far apart the nodes can be */
                double f = n->octA.octaves[i >> 1].lacunarity * (1 << 2 * k);
                if (f < 1 / 62.) { q->coarse = i + 2; if (f > 1 / 125.) q->h = 4; }
                if (f < 1 / 15.5) q->end = i + 2;
            }
            q->slack[0] = w->near[a] + u * upto[q->coarse] * (q->h == 8 ? FIT_OFF_8 : FIT_OFF_4);
            q->slack[1] = q->slack[0] + u * (upto[q->end] - upto[q->coarse]) * FIT_OFF_FINE;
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

static inline int crosses(const Plan *p, int b)
{
    return p->bridge && (b == p->cross[0] || b == p->cross[1] || b == p->cross[2] || b == p->cross[3]);
}

static void plan_init(Plan *p, int biome)
{
    const Rules *r = &RULES;
    p->biome = biome; p->leaf = -1;
    p->bridge = biome >= 0 && BRIDGE[biome];
    /* grove/snowy slopes generate these instead of rivers */
    p->cross[0] = p->cross[2] = river; p->cross[1] = p->cross[3] = frozen_river;
    if (biome == grove) { p->cross[2] = snowy_taiga; p->cross[3] = taiga; }
    if (biome == snowy_slopes) { p->cross[2] = snowy_plains; p->cross[3] = ice_spikes; }
    for (int i = 0; i < r->ncave; i++) if (r->cave[i].biome == biome) p->leaf = i;
    if (p->leaf >= 0) return;

    /* what every combination of bands is */
    int n[AXES], total = 1;
    for (int a = 0; a < AXES; a++) total *= n[a] = r->ne[a] + 1;
    int low = 0, zero = 0, high = 0;            /* the bands of the weirdnesses -501, -1 and 501 */
    for (int k = 0; k < r->ne[W]; k++) { low += r->e[W][k] <= -501; zero += r->e[W][k] <= -1; high += r->e[W][k] <= 501; }
    uint8_t *st = malloc(total);
    int step[AXES] = {[C] = 1, [W] = n[C]}, need[AXES][16] = {{0}};
    step[E] = step[W] * n[W]; step[H] = step[E] * n[E]; step[T] = step[H] * n[H];
    for (int i = 0; i < total; i++)
    {
        int b = r->lut[i], k = i / n[C] % n[W];
        st[i] = biome < 0 ? b : b == biome ? 2 : 0;
        /* a river from -500 to 500, that would be the biome at a weirdness of 501 or -501 */
        if (crosses(p, b) && k > low && k < high && r->lut[i + ((k <= zero ? low : high) - k) * n[C]] == biome) st[i] = 1;
    }
    /* keep the edges that change something, and take the values that rule out the most for their price first */
    float price[AXES];
    for (int a = 0; a < AXES; a++)
    {
        float mass = 0;
        for (int k = 0; k < n[a]; k++)
        {
            int has = 0;
            for (int i = 0; i < total; i += step[a] * n[a])
                for (int j = i + k * step[a], m = j + step[a]; j < m; j++)
                {
                    has |= st[j];
                    if (k && st[j] != st[j - step[a]]) need[a][k - 1] = 1;
                }
            float x0 = k ? r->e[a][k - 1] : -1e9f, x1 = k < r->ne[a] ? r->e[a][k] : 1e9f;
            if (has) mass += 0.5f * (erff(x1 / 4700) - erff(x0 / 4700));
        }
        price[a] = AMOUNT[a] / fmaxf(1e-6f, 1 - mass);
        for (int k = 0; k < r->ne[a]; k++) if (need[a][k]) p->e[a][p->ne[a]++] = r->e[a][k];
    }
    for (int a = 0; a < AXES; a++)
    {
        if (a == C || !p->ne[a]) continue;
        int i = p->n++;
        while (i && price[p->ax[i - 1]] > price[a]) { p->ax[i] = p->ax[i - 1]; i--; }
        p->ax[i] = a;
    }

    int rows = 1, pos[AXES] = {0}, first[AXES][16];
    for (int i = 0; i < p->n; i++) rows *= p->ne[p->ax[i]] + 1;
    if (rows > BANDS || r->ne[C] > 7) { fprintf(stderr, "too many climate ranges, raise BANDS\n"); exit(1); }
    for (int a = 0; a < AXES; a++)
    {
        int m = 0;
        first[a][m++] = 0;
        for (int k = 0; k < r->ne[a]; k++) if (need[a][k]) first[a][m++] = k + 1;
    }
    uint8_t same[4][BANDS];
    memset(same, 0, sizeof same);
    for (int i = 0; i < rows; i++)
    {
        for (int k = p->n - 1, q = i; k >= 0; k--) { pos[p->ax[k]] = q % (p->ne[p->ax[k]] + 1); q /= p->ne[p->ax[k]] + 1; }
        int base = 0;
        for (int a = 0; a < AXES; a++) if (a != C) base += first[a][pos[a]] * step[a];
        for (int k = 0; k <= p->ne[C]; k++)
        {
            uint8_t v = st[base + first[C][k]];
            p->row[i] |= (uint64_t)v << (8 * k);
            for (int s = 0, m = rows; s < p->n; s++)
            {
                m /= p->ne[p->ax[s]] + 1;
                if (!same[s][i / m]) { same[s][i / m] = 1; p->known[s][i / m] = v; }
                else if (p->known[s][i / m] != v) p->known[s][i / m] = 255;
            }
        }
    }
    free(st);
    /* tile.c compares the numbers before they are rounded towards 0, so these are the lowest that are at an edge after it */
    for (int a = 0; a < AXES; a++)
        for (int k = 0; k < p->ne[a]; k++) if (p->e[a][k] <= 0) p->e[a][k] = nextafterf(p->e[a][k] - 1, 1);
}

/* the plans don't depend on the world, so every biome needs only one */
static const Plan *plan_for(int biome)
{
    static pthread_mutex_t lock = PTHREAD_MUTEX_INITIALIZER;
    static Plan *plans[257];
    pthread_mutex_lock(&lock);
    Plan **p = &plans[biome + 1];
    if (!*p) { *p = calloc(1, sizeof(Plan)); plan_init(*p, biome); }
    pthread_mutex_unlock(&lock);
    return *p;
}

void target_init(Target *t, const World *w, int biome, int y)
{
    pthread_once(&rules_once, init_rules);
    t->p = plan_for(biome); t->biome = biome; t->y = y;
    t->d0 = 10000 * (0.49625f - fminf(320, fmaxf(-64, y * 4.0f)) / 128);
    /* Without caves: when no depth is over 0. All caves are at depths from 2000 on and the surface is at 0, so there at
       least 2000^2 speaks for the surface, and 4000 more for every number under 0. The caves' other ranges are inside of
       the surface's, only two of them reach 1000 further in weirdness. At 10000 + e that is worth at most
       e^2 - (e - 1000)^2 = 2000 e - 10^6, so it takes a weirdness over 12500 (1.25) even at depth 0. The ridges are under
       -0.75 there and the terrain is under VALLEY_MAX, so at the heights where this is used (y from 256 on, d0 is
       -15037 at most) the depth is under -10000 and it would take over 32500, but weirdness never gets over 23100 */
    t->depth = t->d0 + 10000 * RULES.land.hi > -2 || t->d0 + 10000 * VALLEY_MAX > -10000;
}

/* ---------------------------------------------------------------------------------------------------- cell by cell */

/* the same as climateToBiome, but it only searches the tree when two biomes are equally near */
static int closest(const int64_t np[6], int depth)
{
    const Rules *r = &RULES;
    int band[AXES];
    int64_t best = 0;
    for (int a = 0; a < AXES; a++)
    {
        band[a] = 0;
        for (int k = 0; k < r->ne[a]; k++) band[a] += np[NP[a]] >= r->e[a][k];
    }
    int biome = r->lut[lut_index(r, band[T], band[H], band[E], band[W], band[C])], same = 0;
    if (!depth) return biome;
    for (int k = -1; k < r->ncave; k++)
    {
        int64_t sum = 0, d = np[NP_DEPTH];
        for (int a = 0; a <= AXES; a++)
        {
            int64_t v = a < AXES ? np[NP[a]] : d, lo, hi;
            if (a < AXES) { lo = k < 0 ? r->lo[a] : r->cave[k].lo[a]; hi = k < 0 ? r->hi[a] : r->cave[k].hi[a]; }
            else if (k < 0) lo = hi = d < 5000 ? 0 : 10000;
            else { lo = r->cave[k].lo[D]; hi = r->cave[k].hi[D]; }
            int64_t o = v < lo ? lo - v : v >= hi ? v - hi + 1 : 0;
            sum += o * o;
        }
        if (k < 0 || sum < best) { best = sum; same = 0; if (k >= 0) biome = r->cave[k].biome; }
        else if (sum == best) same = 1;
    }
    return same ? climateToBiome(VERSION, (const uint64_t *)np, NULL) : biome;
}

int exact_state(const World *w, const Target *t, int x, int z)
{
    int64_t np[6];
    sampleBiomeNoise(&w->bn, np, x, t->y, z, NULL, SAMPLE_NO_BIOME | (t->depth ? 0 : SAMPLE_NO_DEPTH));
    int b = closest(np, t->depth);
    if (b == t->biome) return 2;
    /* rivers generate where weirdness is within 0.05 of 0, this decides what would generate if the river didn't exist */
    if (!crosses(t->p, b) || np[5] > 500 || np[5] < -500) return 0;
    np[5] = np[5] >= 0 ? 501 : -501;
    return closest(np, t->depth) == t->biome;
}

float exact_value(const World *w, int axis, int x, int z, int step)
{
    return sampleClimateOne264(&w->bn, NP[axis], x, z, step > 1 ? SAMPLE_NO_SHIFT : 0);
}

/* The biome of one pixel of a map, looked up alone like the cells that are counted. (genBiomes in cubiomes keeps the last
   biome at scales over 1:4, so there the pixel before decides when two biomes are exactly equally near) */
int exact_pixel(const World *w, const Target *t, int x, int z, int step)
{
    int64_t np[6];
    sampleBiomeNoise(&w->bn, np, x, t->y, z, NULL, SAMPLE_NO_BIOME | (t->depth ? 0 : SAMPLE_NO_DEPTH) | (step > 1 ? SAMPLE_NO_SHIFT : 0));
    return closest(np, t->depth);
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

/* --------------------------------------------------------------------------------- the right code for the processor */

#if defined(__x86_64__) || defined(__i386__)
extern const Kernel KERNEL_AVX2;
#endif
extern const Kernel KERNEL_ANY;

static const Kernel *kernel(void)
{
#if defined(__x86_64__) || defined(__i386__)
    if (__builtin_cpu_supports("avx2") && __builtin_cpu_supports("fma") && __builtin_cpu_supports("popcnt") && __builtin_cpu_supports("bmi")) return &KERNEL_AVX2;
#endif
    return &KERNEL_ANY;
}

Scratch *scratch_new(void) { return kernel()->scratch_new(); }
void scratch_free(Scratch *s) { kernel()->scratch_free(s); }

void tile_start(const World *w, const Target *t, Scratch *s, int tx, int tz) { kernel()->tile_start(w, t, s, tx, tz); }

uint64_t tile_blocks(Scratch *s, uint64_t blocks, uint64_t count[TILE], uint64_t pass[TILE])
{
    return kernel()->tile_blocks(s, blocks, count, pass);
}

void tile_biomes(const World *w, const Target *t, Scratch *s, int x0, int z0, int step, uint8_t out[TAREA])
{
    kernel()->tile_biomes(w, t, s, x0, z0, step, out);
}
