/* Records what functions in fast.c and tile.c get and give, for Replay.lean, which does the same with the model.
   traced.c is tile.c with two changes: cell_states calls seen_settle instead of settle, with a number for each of the 5 places
   where it does that, and cell_depths calls seen_dig instead of dig.
   A float is written as its 32 bits in hexadecimal, and a double as its 64 bits.

   About the numbers: "world" has the noises, "constants" is only for what follows, "height" what target_init finds, "cell" the climate from
   cubiomes, "block" where the cells of a block are (tu and tv), "fit" its polynomials and range, "octaves" what add_octaves adds for some of
   the cells, "range" the range of a cell and "depth" what find_depth does. The other lines are about the logic */
#include <stdio.h>
#include "../fast.c"
#undef KERNEL
#define KERNEL KERNEL_ANY
#include "traced.c"
const Kernel KERNEL_AVX2;      /* not used here */

static uint64_t state = 1;
static uint64_t rnd(void) { state ^= state << 13; state ^= state >> 7; state ^= state << 17; return state * 0x2545f4914f6cdd1dULL; }
static void put(float x) { uint32_t i; memcpy(&i, &x, 4); printf(" %x", i); }

/* ------------------------------------------------------------------------------------------------ what a tile did */

#define MOST_STEPS 24
typedef struct { vf lo, hi; } Pairs;
static Pairs steps[VN][MOST_STEPS], stages[VN][4][AXES + 1];
static int nsteps[VN], nstages[VN], place_of[VN][MOST_STEPS];
enum { ALL_OCTAVES = 4 };       /* the 4th place where cell_states calls settle, after it there is only the one with cubiomes */

static void lane(vf lo, vf hi, int k) { put(lo[k]); put(hi[k]); }

static void tell_depth(const Target *t, const Span *x, Span y)
{
    printf("depth %d", t->y); put(t->d0);
    printf(" %d", VL);
    for (int k = 0; k < VL; k++) { for (int a = C; a < AXES; a++) lane(x[a].lo, x[a].hi, k); }
    for (int k = 0; k < VL; k++) lane(y.lo, y.hi, k);
    printf("\n");
}

/* how a range is made for one lane, if somebody wants to know: how it is done, the numbers that go into it, and the range */
enum { ROUGHLY, STEP, FINER, COARSE, FULL };
static int telling;
static void tell_range(const Scratch *s, int how, int a, int i, int upto, vf lo, vf hi)
{
    if (telling <= 0 || rnd() % 16) return;
    telling--;
    const int k = rnd() % VL, b = BLOCK(i), n = how == COARSE ? a : a + ALL;
    printf("range %d %d %d", how, a, upto);
    for (int j = 0; j < 25; j++) put(s->co[n][b / NB][j][b % NB]);
    put(s->err[n][b]); put(s->tu[i][k]); put(s->tv[i][k]); put(how == ROUGHLY ? 0 : s->val[a][i][k]); lane(lo, hi, k);
    printf("\n");
}

static vi seen_settle(int at, Scratch *s, int i, vf x, vf err)
{
    int k = nsteps[i]++;
    if (at < 5) tell_range(s, (int[]){ ROUGHLY, STEP, COARSE, FULL }[at - 1], C, i, s->tile.fit[C].end + 2 * k, x - err, x + err);
    if (k >= MOST_STEPS) { fprintf(stderr, "too many steps\n"); exit(1); }
    steps[i][k] = (Pairs){x - err, x + err}; place_of[i][k] = at;
    return settle(s, i, x, err);
}

static int seen_dig(Scratch *s, int i, Span *x)
{
    const int stage = nstages[i]++, end = s->tile.fit[C].end + 4, all = s->tile.w->noct[C];
    Pairs *p = stages[i][stage];
    for (int a = 0; a < AXES; a++)
        if (x[a].lo[0] != -FAR)
            tell_range(s, s->got[i] & ALL_IN << a ? FULL : s->got[i] & FINE_IN << a ? COARSE : a == C && stage == 1 ? FINER : ROUGHLY, a, i, end < all ? end : all, x[a].lo, x[a].hi);
    for (int a = 0; a < AXES; a++) p[a] = (Pairs){x[a].lo, x[a].hi};
    Span y[AXES + 1];
    memcpy(y, x, sizeof y);     /* dig changes the weirdness of rivers, after find_depth */
    int r = dig(s, i, x);
    p[D] = (Pairs){x[D].lo, x[D].hi};
    if (telling > 0 && rnd() % 16 == 0) { telling--; tell_depth(s->tile.g, y, x[D]); }
    return r;
}

/* the climate values and all ranges for some vectors of a tile, and what came out for them */
static void trace_tile(const World *w, const Target *t, Scratch *s, Scratch *o, int tx, int tz, int most)
{
    static short all[VN];
    memset(nsteps, 0, sizeof nsteps); memset(nstages, 0, sizeof nstages);
    patch_start(w, t, s, tx, tz);
    begin(s, ~0ULL);
    const uint64_t open = s->tile.open, deep = s->tile.deep;
    cell_states(s, open);
    static uint16_t got[VN];        /* before cell_depths adds more */
    memcpy(got, s->got, sizeof got);
    cell_depths(s, deep);
    /* the ranges that find_bands has before all octaves are in val, from another Scratch */
    static Pairs rough[AXES][VN], coarse[AXES][VN];
    static vf value[AXES][VN];
    patch_start(w, t, o, tx, tz);
    for (int q = 0; q < 4; q++) place(o, q);
    list_blocks(~0ULL, all);
    for (int a = 0; a < AXES; a++)
    {
        find_range(o, a, ~0ULL);
        get_fine(o, a, all, VN);
        for (int i = 0; i < VN; i++)
        {
            vf x = poly(o, a + ALL, i), y = poly(o, a, i) + o->val[a][i], e = SPLAT(o->err[a + ALL][BLOCK(i)]), f = SPLAT(o->err[a][BLOCK(i)]);
            rough[a][i] = (Pairs){x - e, x + e}; coarse[a][i] = (Pairs){y - f, y + f};
        }
        get_all(o, a, all, VN);
        for (int i = 0; i < VN; i++) value[a][i] = got[i] & ALL_IN << a ? s->val[a][i] : o->val[a][i];
    }

    for (int n = 0; n < most; n++)
    {
        /* mostly from blocks that take more work */
        int i, b, want = rnd() % 8;
        for (int tries = 0; tries < 200; tries++)
        {
            i = rnd() % VN; b = BLOCK(i);
            if (want == 7 || (want > 3 ? deep : open) >> b & 1) break;
        }
        Span x[AXES + 1];
        for (int a = 0; a < AXES; a++) x[a] = o->range[a][b / VL];
        for (int a = 0; a < AXES; a++) if (memcmp(&s->range[a][b / VL], &x[a], sizeof x[a]) && (deep >> b & 1)) { fprintf(stderr, "other ranges\n"); exit(1); }
        x[D] = find_depth(&s->tile, x);
        printf("cells %d %d %d %d %d", VL, b, (int)(open >> b & 1), (int)(deep >> b & 1), deep >> b & 1 ? s->rivals[b][0] | s->rivals[b][1] << 8 : 0);
        for (int a = 0; a <= AXES; a++) lane(x[a].lo, x[a].hi, b % VL);
        printf(" %d", nstages[i]);
        int first = 0;      /* the number of ranges before that */
        while (first < nsteps[i] && place_of[i][first] < ALL_OCTAVES) first++;
        printf(" %d", first);
        for (int k = 0; k < VL; k++)
        {
            const int x4 = tx * TILE + i % VROW * VL + k, z4 = tz * TILE + i / VROW;
            int64_t np[6];
            sampleBiomeNoise(&w->bn, np, x4, t->y, z4, NULL, SAMPLE_NO_BIOME);
            printf(" %d %d %d %d", i % VROW * VL + k, i / VROW, s->state[i][k], exact_state(w, t, x4, z4));
            for (int a = 0; a < 6; a++) printf(" %lld", (long long)np[a]);
            for (int a = 0; a < AXES; a++)
            {
                put(exact_value(w, a, x4, z4, 1));
                lane(rough[a][i].lo, rough[a][i].hi, k); lane(coarse[a][i].lo, coarse[a][i].hi, k);
                vf v = value[a][i], e = SPLAT(w->near[a]);
                put(v[k]); lane(v - e, v + e, k);
            }
            for (int m = 0; m < first; m++) lane(steps[i][m].lo, steps[i][m].hi, k);
            for (int m = 0; m < nstages[i]; m++) for (int a = 0; a <= AXES; a++) lane(stages[i][m][a].lo, stages[i][m][a].hi, k);
        }
        printf("\n");
    }
}

/* tile_blocks with random blocks until all are known */
static void trace_blocks(const World *w, const Target *t, Scratch *s, int tx, int tz)
{
    uint64_t c0[TILE], p0[TILE], count[TILE], pass[TILE], known = 0, asked = 0;
    tile_patch_exact(w, t, tx, tz, c0, p0);
    for (int j = 0; j < TILE; j++) { count[j] = rnd(); pass[j] = rnd(); }
    patch_start(w, t, s, tx, tz);
    begin(s, ~0ULL);
    printf("tile %llx", (unsigned long long)(s->tile.open | s->tile.deep));
    for (int j = 0; j < TILE; j++) printf(" %llx %llx %llx %llx", (unsigned long long)c0[j], (unsigned long long)p0[j], (unsigned long long)count[j], (unsigned long long)pass[j]);
    patch_start(w, t, s, tx, tz);
    int n = 0;
    uint64_t want[70], out[70];
    while (~known)
    {
        want[n] = rnd() & rnd() & ~known;
        if (n > 50) want[n] = ~known;
        if (n && rnd() % 2) want[n] &= -want[n];
        out[n] = patch_blocks(s, want[n], count, pass);
        known |= out[n]; asked |= want[n]; n++;
    }
    printf(" %d", n);
    for (int k = 0; k < n; k++) printf(" %llx %llx", (unsigned long long)want[k], (unsigned long long)out[k]);
    for (int j = 0; j < TILE; j++) printf(" %llx %llx", (unsigned long long)count[j], (unsigned long long)pass[j]);
    printf("\n");
}

/* ---------------------------------------------------------------------------------------------- without a world */

static void trace_plan(int biome)
{
    const Plan *p = plan_for(biome);
    int rows = 1;
    printf("plan %d %d %d %d", biome, p->leaf + 1, p->bridge, p->n);
    for (int k = 0; k < p->n; k++) { printf(" %d", p->ax[k]); rows *= p->ne[p->ax[k]] + 1; }
    for (int a = 0; a < AXES; a++) { printf(" %d", p->ne[a]); for (int k = 0; k < p->ne[a]; k++) put(p->e[a][k]); }
    if (p->leaf >= 0) rows = 0;
    printf(" %d", rows);
    for (int i = 0; i < rows; i++) printf(" %llx", (unsigned long long)p->row[i]);
    for (int k = 0, m = 1; k < p->n; k++) { m *= p->ne[p->ax[k]] + 1; for (int i = 0; i < m; i++) printf(" %d", p->known[k][i]); }
    printf("\n");
}

/* a climate value from anywhere, or right at the end of one of the ranges in the tree */
static int64_t climate(void)
{
    int64_t v = rnd() % 3 ? (int64_t)(rnd() % 25001) - 12500 : btree264_param[rnd() % (sizeof btree264_param / sizeof *btree264_param / 2)][rnd() & 1];
    return v + (int64_t)(rnd() % 3) - 1;
}

static void trace_closest(void)
{
    int64_t np[6];
    for (int a = 0; a < 6; a++) np[a] = climate();
    if (rnd() % 2) np[NP_DEPTH] = rnd() % 2 ? 2000 + (int64_t)(rnd() % 12000) : 5000 + (int64_t)(rnd() % 3) - 1;
    printf("closest");
    for (int a = 0; a < 6; a++) printf(" %lld", (long long)np[a]);
    printf(" %d %d %d\n", closest(np, 1), climateToBiome(VERSION, (const uint64_t *)np, NULL), closest(np, 0));
}

static void trace_contest(void)
{
    Span x[AXES + 1];
    vi lose, more;
    int who = (int)(rnd() % (RULES.ncave + 1)) - 1;
    unsigned against = rnd() % 4 ? ~0u >> (31 - RULES.ncave) : rnd() & ~0u >> (31 - RULES.ncave);
    static const float WIDE[] = {0, 1, 30, 1000, 6000, FAR};
    for (int a = 0; a <= AXES; a++) for (int k = 0; k < VL; k++)
    {
        float m = climate() + (rnd() % 1000) * 0.001f, r = WIDE[rnd() % (rnd() % 3 ? 4 : 6)] * (1 + rnd() % 100 * 0.01f);
        x[a].lo[k] = m - r; x[a].hi[k] = m + r;
    }
    vi win = contest(x, who, against, &lose, &more);
    for (int k = 0; k < VL; k++)
    {
        printf("contest %d %u", who + 1, against);
        for (int a = 0; a <= AXES; a++) lane(x[a].lo, x[a].hi, k);
        printf(" %d %d %d\n", win[k] != 0, lose[k] != 0, more[k]);
    }
}

/* a range around m, narrow or wide */
static Span around(float m)
{
    static const float WIDE[] = {0, 0.5f, 3, 30, 300, 2000};
    Span x;
    for (int k = 0; k < VL; k++) { float r = WIDE[rnd() % 6] * (1 + rnd() % 100 * 0.01f), c = m + (int)(rnd() % 7 - 3) * r; x.lo[k] = c - r; x.hi[k] = c + r; }
    return x;
}

/* settle with random cells of a random plan. Half of the time all lanes have the same bands */
static void trace_settle(Scratch *s, int biome)
{
    static Target t;
    const Plan *p = plan_for(biome);
    if (p->leaf >= 0) return;
    t.p = p; t.biome = biome;
    s->tile.g = &t;
    int rows = 1;
    for (int k = 0; k < p->n; k++) rows *= p->ne[p->ax[k]] + 1;
    const int same = rnd() & 1, row = rnd() % rows;
    for (int k = 0; k < VL; k++) { s->idx[0][k] = same ? row : (int)(rnd() % rows); s->state[0][k] = rnd() % 4 ? NONE : rnd() % 3; if (same && s->state[0][k] != NONE) s->idx[0][k] = rnd() % rows; }
    Span x = around(p->ne[C] ? p->e[C][rnd() % p->ne[C]] : 0);
    vf m = (x.lo + x.hi) * 0.5f, e = (x.hi - x.lo) * 0.5f;
    printf("settle %d %d", biome, VL);
    for (int k = 0; k < VL; k++)
    {
        int d[4], q = s->idx[0][k];
        for (int a = p->n - 1; a >= 0; a--) { d[a] = q % (p->ne[p->ax[a]] + 1); q /= p->ne[p->ax[a]] + 1; }
        for (int a = 0; a < p->n; a++) printf(" %d", d[a]);
        printf(" %d", s->state[0][k]); lane(m - e, m + e, k);
    }
    settle(s, 0, m, e);
    for (int k = 0; k < VL; k++) printf(" %d", s->state[0][k]);
    printf("\n");
}

/* the ranges around a place that is about as far from a cave as from the surface: inside of the box of a cave, but for one
   climate value, and with the depth where the two distances are the same */
static void tie(const Tile *t, Target *g, Span *x)
{
    const Leaf *l = &RULES.cave[rnd() % RULES.ncave];
    const int out = rnd() % 3 ? W : rnd() % AXES;
    double sum = 0;
    for (int a = 0; a < AXES; a++)
    {
        float m = a != out ? l->lo[a] + (l->hi[a] - l->lo[a]) * (0.25f + rnd() % 50 * 0.01f) : (int)(rnd() % 1001) - 500;
        for (int k = 0; k < VL; k++) { float c = (int)m + (int)(rnd() % 5) - 2, r = rnd() % 2 * 0.25f; x[a].lo[k] = c - r; x[a].hi[k] = c + r; }
        if (a == out) { double b = a == W && rnd() % 2 ? (m < 0 ? -501 : 501) : m, d = outside(SPLAT((float)b), l->lo[a], l->hi[a])[0]; sum = d * d; }
    }
    int d = 0;
    for (; d < 30000; d++)
    {
        double e = outside_depth(SPLAT((float)d), (int)(l - RULES.cave) + 1)[0], f = outside_depth(SPLAT((float)d), 0)[0];
        if (f * f >= sum + e * e) break;
    }
    g->d0 = 0;
    Span y = find_depth(t, x);
    g->d0 = d - (int)((y.lo[0] + y.hi[0]) * 0.5f) + (int)(rnd() % 5) - 2;
}

/* dig with random ranges at a depth where the caves compete with the surface */
static void trace_dig(Scratch *s, int biome)
{
    static Target t;
    const Plan *p = plan_for(biome);
    t.p = p; t.biome = biome; t.d0 = (int)(rnd() % 20000) - 5000;
    s->tile.g = &t;
    Span x[AXES + 1];
    for (int a = 0; a < AXES; a++) x[a] = around(a == W && rnd() % 2 ? (int)(rnd() % 1001) - 500 : climate());
    if (rnd() % 2) tie(&s->tile, &t, x);
    s->rivals[0][0] = rnd() % 3 ? 63 : rnd() & 63; s->rivals[0][1] = !p->bridge ? 0 : rnd() % 3 ? 63 : rnd() & 63;
    for (int k = 0; k < VL; k++) { s->state[0][k] = p->leaf >= 0 ? 0 : p->bridge && rnd() % 3 ? 1 : 2; s->amb[0][k] = rnd() % 5 ? -1 : 0; }
    const vi st = s->state[0], wait = s->amb[0];
    Span y[AXES + 1];
    memcpy(y, x, sizeof y);
    dig(s, 0, y);
    for (int k = 0; k < VL; k++)
    {
        printf("dig %d %d %d %d %d", biome, s->rivals[0][0], s->rivals[0][1], st[k], wait[k] != 0);
        for (int a = 0; a < AXES; a++) lane(x[a].lo, x[a].hi, k);
        lane(y[D].lo, y[D].hi, k);
        printf(" %d %d\n", s->state[0][k], s->amb[0][k] != 0);
    }
}

/* --------------------------------------------------------------------------------------- the numbers behind the ranges */

static void put2(double x) { uint64_t i; memcpy(&i, &x, 8); printf(" %llx", (unsigned long long)i); }
static void put_noise(const DoublePerlinNoise *n, int i)
{
    const PerlinNoise *p = &(i & 1 ? &n->octB : &n->octA)->octaves[i >> 1];
    put2(p->a); put2(p->b); put2(p->c); printf(" ");
    for (int k = 0; k < 257; k++) printf("%02x", p->d[k]);
}

/* what cubiomes gets for a cell */
static void trace_cell(const World *w, int x, int y, int z)
{
    int64_t np[6];
    sampleBiomeNoise(&w->bn, np, x, y, z, NULL, SAMPLE_NO_BIOME);
    printf("cell %d %d %d", x, y, z);
    for (int a = 0; a < AXES; a++) put(exact_value(w, a, x, z, 1));
    for (int a = 0; a < 6; a++) printf(" %lld", (long long)np[a]);
    printf("\n");
}

/* where the cells of a block are, its polynomials and its ranges, and octaves for some of the cells */
static void trace_block(const World *w, const Target *t, Scratch *s, int tx, int tz, int b)
{
    static vf val[VN];
    static short all[VN];
    patch_start(w, t, s, tx, tz);
    for (int q = 0; q < 4; q++) place(s, q);
    const int n = list_blocks(1ULL << b, all);
    printf("block %d %d %d", tx, tz, b);
    for (int j = 0; j < BL; j++) for (int i = 0; i < BL; i++)
    {
        const int at = (b / NB * BL + j) * TILE + b % NB * BL + i;
        put(((float *)s->tu)[at]); put(((float *)s->tv)[at]);
    }
    printf("\n");
    for (int a = 0; a < AXES; a++)
    {
        fit_axis(s, a);
        printf("fit %d", a);
        for (int m = a; m <= a + ALL; m += ALL) { for (int j = 0; j < 25; j++) put(s->co[m][b / NB][j][b % NB]); put(s->err[m][b]); }
        s->tile.fitted |= 1 << a;
        find_range(s, a, 1ULL << b);
        put(s->ru[b]); put(s->rv[b]); lane(s->range[a][b / VL].lo, s->range[a][b / VL].hi, b % VL);
        printf("\n");
        /* some octaves at some vectors, in one step or two */
        short list[VN];
        int m = 0, from = rnd() % w->noct[a], to = from + 1 + rnd() % (w->noct[a] - from), mid = rnd() % 2 ? to : from + rnd() % (to - from);
        for (int k = 0; k < n; k++) if (rnd() % 3) list[m++] = all[k];
        if (!m) list[m++] = all[rnd() % n];
        for (int k = 0; k < m; k++) val[list[k]] = (vf){0};
        add_octaves(s, a, mid, to, list, m, val);
        add_octaves(s, a, from, mid, list, m, val);
        printf("octaves %d %d %d %d %d", a, from, mid, to, m * VL);
        for (int k = 0; k < m; k++) for (int l = 0; l < VL; l++) { printf(" %d", list[k] / VROW % BL * BL + (list[k] % VROW * VL + l) % BL); put(val[list[k]][l]); }
        printf("\n");
    }
}

/* find_depth with any ranges, which can be large, or different ones in every lane */
static void trace_depth(Scratch *s, Target *t)
{
    static const float WIDTH[6] = {0.25f, 1, 20, 300, 5000, 1e8f};
    Span x[AXES + 1];
    for (int a = 0; a < AXES; a++)
    {
        const int same = rnd() % 2, r = rnd() % 6;
        float m = 0, h = 0;
        for (int k = 0; k < VL; k++)
        {
            if (!k || !same) { m = (int)(rnd() % 50000) * 0.8f - 20000; h = WIDTH[same ? r : rnd() % 6] * (1 + rnd() % 100 * 0.01f); }
            x[a].lo[k] = m - h + (int)(rnd() % 20); x[a].hi[k] = m + h + (int)(rnd() % 20) + 20;
        }
    }
    s->tile.g = t;
    tell_depth(t, x, find_depth(&s->tile, x));
}

static void trace_numbers(Scratch *s, int lb)
{
    static World w;
    static Target t;
    world_init(&w, rnd(), lb);
    printf("world %d", lb);
    for (int i = 0; i < 2 * w.bn.climate[NP_SHIFT].octA.octcnt; i++) put_noise(&w.bn.climate[NP_SHIFT], i);
    for (int a = 0; a < AXES; a++) for (int i = 0; i < w.noct[a]; i++) put_noise(&w.bn.climate[NP[a]], i);
    printf("\n");
    for (int n = 0; n < 6; n++)
    {
        const int r = (int[]){500, 7500000, 16770000}[n % 3], x = (int)(rnd() % (2 * r + 1)) - r, z = (int)(rnd() % (2 * r + 1)) - r;
        for (int k = 0; k < 8; k++) trace_cell(&w, x + rnd() % 64, (int)(rnd() % 100) - 18, z + rnd() % 64);
        target_init(&t, &w, 1, (int)(rnd() % 96) - 16);
        trace_block(&w, &t, s, x >> TBITS, z >> TBITS, rnd() % (NB * NB));
    }
}

int main(int argc, char **argv)
{
    const int worlds = argc > 1 ? atoi(argv[1]) : 40;
    if (argc > 2) state = strtoull(argv[2], NULL, 10);
    pthread_once(&rules_once, init_rules);
    Scratch *s = scratch_make(), *o = scratch_make();
    static World w;
    static Target t;
    static int biomes[256], nb;
    for (int b = 0; b < 256; b++)
    {
        int has = 0;
        for (int i = 0; i < lut_index(&RULES, RULES.ne[T], RULES.ne[H], RULES.ne[E], RULES.ne[W], RULES.ne[C]); i++) has |= RULES.lut[i] == b;
        for (int k = 0; k < RULES.ncave; k++) has |= RULES.cave[k].biome == b;
        if (has) { biomes[nb++] = b; trace_plan(b); }
    }
    for (int n = 0; n < worlds * 100; n++) trace_closest();
    for (int n = 0; n < worlds * 100 / VL; n++) trace_contest();
    for (int n = 0; n < worlds * 100 / VL; n++) { trace_settle(s, biomes[rnd() % nb]); trace_dig(s, biomes[rnd() % nb]); }
    for (int y = -30; y < 100; y++) { target_init(&t, &w, 1, y); printf("height %d", y); put(t.d0); printf(" %d\n", t.depth); }
    for (int n = 0; n < worlds * 10; n++) { target_init(&t, &w, 1, (int)(rnd() % 100) - 18); trace_depth(s, &t); }
    for (int n = 0; n < 2 + worlds / 20; n++) trace_numbers(s, n & 1);
    for (int n = 0; n < worlds; n++)
    {
        const int lb = rnd() % 3 == 0;
        world_init(&w, rnd(), lb);
        printf("constants %d\n", lb);
        for (int k = 0; k < 6; k++)
        {
            int r = rnd() & 1 ? 7499000 : 5000, x = (int)(rnd() % (2 * r + 1)) - r, z = (int)(rnd() % (2 * r + 1)) - r;
            int64_t np[6];
            sampleBiomeNoise(&w.bn, np, x, 0, z, NULL, SAMPLE_NO_BIOME);
            int y = k == 0 ? 64 : k < 4 ? ((int)np[NP_DEPTH] - (int)(rnd() % 14000) - 500) * 32 / 10000 : (int)(rnd() % 100) - 20;
            int b = k == 5 ? RULES.cave[rnd() % RULES.ncave].biome : k == 4 ? biomes[rnd() % nb] : cell_biome(&w, x, y, z);
            target_init(&t, &w, b, y);
            printf("target %d %d", b, t.depth);
            for (int a = 0; a < AXES; a++) printf(" %d", w.fit[0][a].coarse < w.noct[a]);
            printf("\n");
            telling = 40;
            trace_tile(&w, &t, s, o, x >> TBITS, z >> TBITS, 6);
            telling = 0;
            if (k % 2) trace_blocks(&w, &t, s, x >> TBITS, z >> TBITS);
        }
    }
    return 0;
}
