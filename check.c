/* check.c: tests the fast way of finding biomes against cubiomes, run it with make check. It should end with 0 problems,
   whatever the PC and the compiler.

   The first part calculates the numbers again that tile.c and fast.c rely on, and tries out what they say about the
   biomes' climate and the terrain. The second part looks at random tiles in random worlds: whether every range that
   tile.c calculates has the value from cubiomes in it, and whether the biomes are the same cell by cell. */
#include "fast.c"
#undef KERNEL
#define KERNEL KERNEL_ANY
#include "tile.c"

static int problems;

static void test(int ok, const char *what, double is, double most)
{
    printf("  %-66s %10.6g, up to %g%s\n", what, is, most, ok ? "" : "   WRONG");
    problems += !ok;
}

static uint64_t state;

static uint64_t rnd(void)
{
    uint64_t z = state += 0x9e3779b97f4a7c15ULL;
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static double uniform(double a, double b) { return a + (b - a) * (rnd() >> 11) / 9007199254740992.; }

static double larger(double a, double b) { return a > b ? a : b; }

/* ------------------------------------------------------------------------------------------------- the constants */

#define UNIT 16777216.      /* 1 / u */

static double fade0(double x) { return x * x * x * (x * (x * 6 - 15) + 10); }
static double fade1(double x) { return 30 * x * x * (1 - x) * (1 - x); }
static double fade2(double x) { return 60 * x * (1 - x) * (1 - 2 * x); }

/* the largest sum of two of these, which is the most a gradient can give at a distance of a b c */
static double two(double a, double b, double c) { return a + b + c - fmin(a, fmin(b, c)); }

/* a + t (b - a) in floats, when a and b are at most this and off by this much, and t by et, in u */
typedef struct { double most, off; } Off;
static Off mix_off(double t, double et, Off a, Off b)
{
    double d = a.most + b.most, r = (1 - t) * a.most + t * b.most;
    return (Off){r, (1 - t) * a.off + t * b.off + d * et + 2 * t * d + r};
}

static void check_noise(void)
{
    enum { N = 64 };
    printf("rounding, in 2^-24:\n");
    /* the game's fade and the one in tile.c, for every float from 2^-10 to 1 (below that they are off by less than 2^-28) */
    static double game[N + 2], ours;
    for (uint32_t b = 0x3a800000; b <= 0x3f800000; b++)
    {
        float x;
        memcpy(&x, &b, sizeof x);
        double y = fade0(x), e = fabs(x * x * x * (x * (x * 6.0f - 15.0f) + 10.0f) - y) * UNIT, f = fabs(FADE(x) - y) * UNIT;
        int k = (int)(x * N);
        if (e > game[k + 1]) game[k + 1] = e;
        if (f > ours) ours = f;
    }
    for (int k = 0; k <= N; k++) game[k] = larger(game[k], game[k + 1]);    /* around k / N */
    test(ours <= FADE_OFF, "fade in tile.c", ours, FADE_OFF);

    double value = 0, slope = 0, bend = 0, g = 0, cells = 0, lines = 0;
    for (int ix = 0; ix <= N; ix++)
    for (int iy = 0; iy <= N; iy++)
    for (int iz = 0; iz <= N; iz++)
    {
        const double p[3] = {ix / (double)N, iy / (double)N, iz / (double)N};
        double t[3], v = 0, d = 0, d2 = 0, e = 0;
        for (int i = 0; i < 3; i++) t[i] = fade0(p[i]);
        /* the most a noise and its slope can be: the best gradient at every corner */
        for (int c = 0; c < 8; c++)
        {
            const int cx = c & 1, cy = c >> 1 & 1, cz = c >> 2;
            const double x = fabs(p[0] - cx), y = fabs(p[1] - cy), z = fabs(p[2] - cz), w = (cy ? t[1] : 1 - t[1]) * (cz ? t[2] : 1 - t[2]);
            v += w * (cx ? t[0] : 1 - t[0]) * two(x, y, z);
            /* the slope along x is w (s' (gx x + gy y + gz z) + s gx), where s' has the sign that makes the corner weaker away from it */
            double s = cx ? t[0] : 1 - t[0], s1 = fade1(p[0]), a = fabs(s - s1 * x);
            d += w * larger(a + s1 * larger(y, z), s1 * (y + z));
            /* and the slope of that: w (s'' (gx x + gy y + gz z) + 2 s' gx) */
            double s2 = fade2(p[0]) * (cx ? 1 : -1), a2 = fabs(s2 * (p[0] - cx) + 2 * s1 * (cx ? 1 : -1));
            d2 += w * larger(a2 + fabs(s2) * larger(y, z), fabs(s2) * (y + z));
        }
        value = larger(value, v); slope = larger(slope, d); bend = larger(bend, d2);
        /* samplePerlinf in cubiomes: the far distances are rounded and the sum of two */
        Off q[8];
        for (int c = 0; c < 8; c++)
        {
            double m = two(fabs(p[0] - (c & 1)), fabs(p[1] - (c >> 1 & 1)), fabs(p[2] - (c >> 2)));
            q[c] = (Off){m, 2 * m};
        }
        for (int c = 0; c < 4; c++) q[c] = mix_off(t[0], game[ix], q[2 * c], q[2 * c + 1]);
        for (int c = 0; c < 2; c++) q[c] = mix_off(t[1], game[iy], q[2 * c], q[2 * c + 1]);
        g = larger(g, mix_off(t[2], game[iz], q[0], q[1]).off);
        /* add_cells and add_grid: the numbers in the table, the sum of two of them, the far distance, a product, two sums */
        for (int c = 0; c < 4; c++)
        {
            double x = fabs(p[0] - (c & 1)), z = fabs(p[2] - (c >> 1)), m = (1 - t[1]) * two(x, p[1], z) + t[1] * two(x, 1 - p[1], z);
            q[c] = (Off){m, 6 * m};
            /* with factors: the table, the sum, 6 in one direction and 6 in the other one. 1 - t is rounded as a part of 1 */
            double wx = c & 1 ? t[0] : 1 - t[0], wz = c >> 1 ? t[2] : 1 - t[2];
            e += m * (14 * wx * wz + (FADE_OFF + 1) * (wx + wz));
        }
        lines = larger(lines, e);
        for (int c = 0; c < 2; c++) q[c] = mix_off(t[0], FADE_OFF, q[2 * c], q[2 * c + 1]);
        cells = larger(cells, mix_off(t[2], FADE_OFF, q[0], q[1]).off);
    }
    test(g <= GAME_OFF, "a noise in cubiomes", g, GAME_OFF);
    test(cells <= OURS_OFF, "a noise in add_cells and add_grid", cells, OURS_OFF);
    test(lines <= OURS_OFF, "a noise in add_shift and fit_nodes", lines, OURS_OFF);
    printf("a noise of amplitude 1:\n");
    test(value <= PERLIN_MAX, "the most it can be", value, PERLIN_MAX);
    test(slope <= SLOPE_MAX, "its slope", slope, SLOPE_MAX);
    test(bend <= BEND_MAX, "the slope of that", bend, BEND_MAX);
}

/* The rounding of a polynomial: r[k] is for coefficient k from through5, for nodes up to s and coefficients up to b[k] */
static void through5_off(double s, const double b[5], double r[5])
{
    r[0] = 0;
    r[1] = (8 * 2 * s + 2 * s) / 12 + 3 * b[1];                             /* d1 and d2; the difference, q / 12 and the product */
    r[2] = (16 * 2 * s + 2 * s + 34 * s + 30 * s) / 24 + 3 * b[2];          /* s1, s2, 16 s1 - s2, 30 m */
    r[3] = (2 * s + 2 * 2 * s) / 12 + 3 * b[3];
    r[4] = (2 * s + 4 * 2 * s + 10 * s + 6 * s) / 24 + 3 * b[4];
}

/* what fit_nodes and poly are off by for nodes that are part of a lattice cell apart, up to reach nodes from the middle one */
static double fit_off(double part, double reach)
{
    static const double ANY[5] = {1, 18 / 12., 64 / 24., 6 / 12., 16 / 24.};    /* the most the coefficients can be for nodes up to 1 */
    const double m = PERLIN_MAX, a = SLOPE_MAX * part, b = BEND_MAX * part * part;
    /* the same for a noise. Differences of nodes are at most the slope times the distance, and second differences the bend
       times its square: 8 d1 - d2, 16 (s1 - 2 m) - (s2 - 2 m), d2 - 2 d1, and s2 - 4 s1 + 6 m are 20 a, 20 b, 2 b and 4 b */
    const double smooth[5] = {m, fmin(ANY[1] * m, 20 * a / 12), fmin(ANY[2] * m, 20 * b / 24), fmin(ANY[3] * m, 2 * b / 12), fmin(ANY[4] * m, 4 * b / 24)};
    double gain = 0, r[5], first = 0, second = 0, sum = 0;
    for (int i = -200; i <= 200; i++)
    {   /* how much larger the interpolation makes a difference in the nodes */
        double x = i / 200. * reach, y = 0;
        for (int k = -2; k <= 2; k++)
        {
            double c = 1;
            for (int l = -2; l <= 2; l++) if (l != k) c *= (x - l) / (k - l);
            y += fabs(c);
        }
        gain = larger(gain, y);
    }
    through5_off(m, smooth, r);
    for (int k = 0; k < 5; k++) first += r[k] * pow(reach, k);
    for (int k = 0; k < 5; k++)
    {   /* the other direction, for coefficient k of the first one */
        double c[5];
        for (int l = 0; l < 5; l++) c[l] = !k ? smooth[l] : !l ? smooth[k] : fmin(ANY[l] * smooth[k], ANY[k] * smooth[l]);
        through5_off(smooth[k], c, r);
        for (int l = 0; l < 5; l++)
        {
            second += r[l] * pow(reach, k + l);
            sum += (2 * k + 1 + 2 * l + 1 + 1) * c[l] * pow(reach, k + l);      /* the sums and products in poly, and adding two of them */
        }
    }
    return gain * gain * OURS_OFF + gain * first + second + sum;
}

/* the weight of lattice line l at x, and that times the distance to it: a noise is the sum over the lattice points of
   products of such numbers for both directions, see OFF */
static void line_weights(double x, int l, double w[2])
{
    double d = x - l, s = fabs(d) < 1 ? 1 - fade0(fabs(d)) : 0;
    w[0] = s; w[1] = s * d;
}

static void check_fits(void)
{
    static const int ROWS[8][2] = {{4, 4}, {4, 8}, {4, 16}, {4, 32}, {4, 64}, {8, 16}, {8, 32}, {8, 64}};  /* node distance, its part of a lattice cell */
    printf("rounding of the polynomials, in 2^-24:\n");
    double f = 337 / 331. / 16, a = fit_off(f, 1), b = fit_off(f, 2), c = fit_off(4 * f, 2);
    test(a <= FIT_OFF_8, "nodes every 8 cells", a, FIT_OFF_8);
    test(b <= FIT_OFF_4, "nodes every 4 cells, lattice points at least every 64", b, FIT_OFF_4);
    test(c <= FIT_OFF_FINE, "nodes every 4 cells, lattice points at least every 16", c, FIT_OFF_FINE);
    printf("polynomials, how much of the table is used:\n");
    for (int r = 0; r < 8; r++)
    {
        const double reach = 8. / ROWS[r][0];       /* in nodes */
        double most = 0;
        for (int bin = 0; bin < 64; bin++)
        {
            double worst = 0;
            for (int half = 0; half < 2; half++)
                for (int k = 0; k <= 16; k++)
                {
                    const double f = (half ? 337 / 331. : 1) / ROWS[r][1], at = (bin + k / 16.) / 64;
                    double off[2] = {0, 0};
                    for (int i = -48; i <= 48; i++)
                    {
                        const double x = i / 48. * reach;
                        double sum[2] = {0, 0};
                        for (int l = -1; l <= 2; l++)
                        {
                            double w[2], v[2], p[2] = {0, 0};
                            line_weights(at + x * f, l, w);
                            for (int a = -2; a <= 2; a++)
                            {
                                double c = 1;
                                for (int b = -2; b <= 2; b++) if (b != a) c *= (x - b) / (a - b);
                                line_weights(at + a * f, l, v);
                                p[0] += c * v[0]; p[1] += c * v[1];
                            }
                            sum[0] += fabs(w[0] - p[0]); sum[1] += fabs(w[1] - p[1]);
                        }
                        off[0] = larger(off[0], sum[0]); off[1] = larger(off[1], sum[1]);
                    }
                    worst = larger(worst, off[0] + off[1]);
                }
            most = larger(most, worst * 1e5 / OFF[r][bin < 32 ? bin : 63 - bin]);
        }
        char what[80];
        snprintf(what, sizeof what, "nodes every %d cells, lattice points every %d", ROWS[r][0], ROWS[r][0] * ROWS[r][1]);
        test(most <= 1, what, most, 1);
    }
}

/* ------------------------------------------------------------------------------------------- biomes and the terrain */

static double part(int x, const Leaf *l, int a)
{
    double lo = l->lo[a], hi = l->hi[a];
    return x < lo ? lo - x : x >= hi ? x - hi + 1 : 0;
}

/* what comes from the value a in contest, for x: the square of the distance to 1 minus the one to 0 */
static double apart(int x, const Leaf *l, const Leaf *m, int a)
{
    double p = part(x, l, a), q = part(x, m, a);
    if (a == D)
    {   /* the surface is at the depths 0 and 10000 */
        Leaf low = {.lo = {[D] = 0}, .hi = {[D] = 0}}, high = {.lo = {[D] = 10000}, .hi = {[D] = 10000}};
        if (l->biome < 0) p = fmin(part(x, &low, D), part(x, &high, D));
        if (m->biome < 0) q = fmin(part(x, &low, D), part(x, &high, D));
    }
    return (q - p) * (q + p);
}

/* that contest finds the lowest and highest numbers: see Pair */
static void check_pairs(void)
{
    const Rules *r = &RULES;
    int bad = 0, sides = 0;
    Leaf all[CAVES + 1];
    for (int a = 0; a < AXES; a++) { all[0].lo[a] = r->lo[a]; all[0].hi[a] = r->hi[a]; }
    all[0].biome = -1;
    for (int k = 0; k < r->ncave; k++) all[k + 1] = r->cave[k];
    for (int i = 0; i <= r->ncave; i++)
        for (int j = 0; j <= r->ncave; j++)
        {
            if (i == j) continue;
            const Pair *p = &r->pair[i][j];
            for (int a = 0; a <= AXES; a++)
            {
                const Side *s = NULL;
                for (int k = 0; k < p->n; k++) if (p->side[k].axis == a) s = &p->side[k];
                int way = 0, turned = 0;
                double last = apart(-50000, &all[i], &all[j], a);
                for (int x = -50000; x <= 50000; x++)
                {
                    double v = apart(x, &all[i], &all[j], a);
                    int now = (v > last) - (v < last);
                    last = v;
                    if (a < AXES && !s) { bad += v != 0; continue; }
                    if (s && x >= s->from && x < s->to) { bad += v != 0; way = 0; continue; }     /* it can turn around here */
                    if (a == D && p->peak && x == 4999) { bad += v != p->peak || (now && way && now != way); way = 0; turned = 1; continue; }
                    if (a == D && p->peak && x == 5000) { bad += v != p->peak; continue; }
                    if (now && way && now != way) bad++;
                    if (now) way = now;
                }
                bad += a == D && p->peak && !turned;
                sides++;
            }
        }
    int out = 0;        /* what target_init says about them */
    for (int k = 0; k < r->ncave; k++)
    {
        for (int a = 0; a < AXES; a++) out += r->cave[k].lo[a] < r->lo[a] - (a == W ? 1000 : 0) || r->cave[k].hi[a] > r->hi[a] + (a == W ? 1000 : 0);
        out += r->cave[k].lo[D] < 2000;
    }
    printf("biomes:\n");
    test(!out, "caves outside of the surface's climate or too high up", out, 0);
    test(!bad, "wrong differences between the distances to two biomes", bad, 0);
    test(sides == (r->ncave + 1) * r->ncave * (AXES + 1), "values compared", sides, sides);

    /* the biomes by table and by the caves' list, against the tree. Half of the points are on edges */
    int other = 0;
    for (int n = 0; n < 1000000; n++)
    {
        int64_t np[6];
        for (int a = 0; a < AXES; a++)
        {
            const Leaf *l = &all[rnd() % (r->ncave + 1)];
            np[NP[a]] = rnd() & 1 ? (int64_t)uniform(-16000, 16000) : (int64_t)(rnd() & 1 ? l->lo[a] : rnd() & 1 ? l->hi[a] : r->e[a][rnd() % r->ne[a]]) + (int)(rnd() % 3) - 1;
        }
        np[NP_DEPTH] = rnd() & 3 ? (int64_t)uniform(-3000, 14000) : (int64_t)(rnd() % 23) * 500;
        other += closest(np, 1) != climateToBiome(VERSION, (const uint64_t *)np, NULL);
        /* see target_init: there are no caves at depths under 0 up to this weirdness */
        np[NP_DEPTH] = -(int64_t)(rnd() % 5000);
        if (llabs(np[NP_WEIRDNESS]) > 12499) np[NP_WEIRDNESS] = 0;
        other += closest(np, 0) != climateToBiome(VERSION, (const uint64_t *)np, NULL);
    }
    test(!other, "wrong biomes for 2000000 climates", other, 0);
}

/* a place on a spline, often one of its points or in the middle between two of them */
static double between(const float *at, int n)
{
    int i = rnd() % n, k = rnd() % 3;
    return !k ? at[i] : k == 1 && i ? (at[i - 1] + at[i]) / 2 : uniform(at[0] - 0.5, at[n - 1] + 0.5);
}

static void check_terrain(void)
{
    static World w;
    static Target t;
    Tile tile = {.w = &w, .g = &t};
    world_init(&w, 1, 0);
    target_init(&t, &w, dripstone_caves, 0);
    const Terrain *l = &RULES.land;
    double over = 0, slope[3] = {0};
    for (int n = 0; n < 100000; n++)
    {
        /* small and large ranges, then places in them. The knots of the splines are in there often enough */
        Span x[AXES + 1];
        const double size = pow(10, uniform(-1, 4));
        for (int a = C; a < AXES; a++)
            for (int k = 0; k < VL; k++)
            {   /* half of them at the points of a spline */
                const Knots *q = a == C ? &l->c : &l->e[l->c.of[rnd() % l->c.n]];
                const float at = a == W ? (rnd() & 1 ? 1 : -1) * (2 / 3.f + (rnd() & 1 ? 1 : -1) * (1 - l->at[rnd() % RIDGES]) / 3) : q->at[rnd() % q->n];
                x[a].lo[k] = rnd() & 1 ? uniform(-13000, 11000) : 10000 * at - uniform(0, size); x[a].hi[k] = x[a].lo[k] + uniform(0, size);
            }
        Span d = find_depth(&tile, x);
        for (int m = 0; m < 20 * VL; m++)
        {
            const int k = m % VL;
            float v[3], p[4];
            for (int a = C; a < AXES; a++) v[a - C] = m < 2 * VL ? x[a].lo[k] : m < 4 * VL ? x[a].hi[k] : uniform(x[a].lo[k], x[a].hi[k]);
            for (int a = 0; a < 3; a++) v[a] *= 1e-4f;
            p[SP_CONTINENTALNESS] = v[0]; p[SP_EROSION] = v[1]; p[3] = v[2];
            p[SP_RIDGES] = -3 * (fabsf(fabsf(v[2]) - 0.6666667f) - 0.33333334f);
            double y = t.d0 + 10000. * getSpline(w.bn.sp, p);
            over = larger(over, larger(d.lo[k] + 1 - y, y - (d.hi[k] - 1)));
        }
    }
    double high = -FAR;
    for (double r = RIDGES_MIN; r <= -0.75; r += 1 / 1024.)
        for (int c = 0; c < l->ncurve; c++)
        {
            int i = 0;
            while (i < RIDGES && l->at[i] < r) i++;
            double d = r - l->at[i ? i - 1 : 0], y = 0;
            for (int k = 6; k >= 0; k--) y = y * d + l->curve[c].c[i][k];
            high = larger(high, y);
        }
    for (int n = 0; n < 2000000; n++)
    {   /* the slopes. It is steepest in the middle between two points of a spline */
        const Knots *e = &l->e[l->c.of[rnd() % l->c.n]];
        const double at[3] = {between(l->c.at, l->c.n), between(e->at, e->n), between(l->at, RIDGES)};
        for (int a = 0; a < 3; a++)
        {
            double y[2];
            for (int k = 0; k < 2; k++)
            {
                float p[4] = {0};
                p[SP_CONTINENTALNESS] = at[0]; p[SP_EROSION] = at[1]; p[SP_RIDGES] = at[2];
                p[a == 0 ? SP_CONTINENTALNESS : a == 1 ? SP_EROSION : SP_RIDGES] += k ? 0.0005f : -0.0005f;
                y[k] = getSpline(w.bn.sp, p);
            }
            slope[a] = larger(slope[a], fabs(y[1] - y[0]) / 0.001);
        }
    }
    printf("terrain:\n");
    test(slope[0] <= 90, "how fast it changes with continentalness", slope[0], 90);
    test(slope[1] <= 35, "with erosion", slope[1], 35);
    test(slope[2] <= 3.5, "with the ridges", slope[2], 3.5);
    test(high <= VALLEY_MAX, "the highest it is at a weirdness over 1.25", high, VALLEY_MAX);
    test(over <= 0.5, "the most it was out of its range, times 10000", over, 0.5);
}

/* ------------------------------------------------------------------------------------------------------- the ranges */

/* how far the values are from the middle of their range, as a part of what is allowed */
enum { BLOCK_RANGE, ROUGH, PAIR, COARSE, DIRECT, DEPTH, STEPS };
static double used[STEPS][AXES + 1];

static void use(int step, int a, float value, float middle, float err)
{
    if (err < FAR) used[step][a] = larger(used[step][a], fabsf(value - middle) / err);
}

/* compares all ranges for some of the cells of a tile with cubiomes */
static void check_ranges(Scratch *s, const World *w, int x0, int z0, int step, int y)
{
    static Target t;
    static short all[VN];
    static vf fine[VN], sum[VN];
    target_init(&t, w, -1, y);
    set_up(s, w, &t, x0, z0, step);
    for (int q = 0; q < 4; q++) place(s, q);
    for (int i = 0; i < VN; i++) all[i] = i;
    const int n = list_blocks(~0ULL, all), skip = 1 + rnd() % 13;
    for (int a = 0; a < AXES; a++)
    {
        const int from = s->tile.fit[a].coarse, end = s->tile.fit[a].end, cnt = w->noct[a];
        static float exact[TAREA];
        find_range(s, a, ~0ULL);
        for (int i = skip; i < TAREA; i += 13) exact[i] = exact_value(w, a, x0 + (i & TMASK) * step, z0 + (i >> TBITS) * step, step);
#define EACH_CELL for (int i = skip, v, b; v = i / VL, b = BLOCK(v), (void)v, (void)b, i < TAREA; i += 13)
        EACH_CELL
        {
            float lo = s->range[a][b / VL].lo[b % VL], hi = s->range[a][b / VL].hi[b % VL];
            use(BLOCK_RANGE, a, exact[i], (lo + hi) / 2, lo < -FAR / 2 ? FAR : (hi - lo) / 2);
            use(ROUGH, a, exact[i], poly(s, a + ALL, v)[i % VL], s->err[a + ALL][b]);
        }
        memset(fine, 0, sizeof fine);
        for (int o = end; o < cnt; o += 2)
        {
            add_octaves(s, a, o, o + 2, all, n, fine);
            EACH_CELL use(PAIR, a, exact[i], poly(s, a + ALL, v)[i % VL] + fine[v][i % VL], s->err[a + ALL][b] - w->rest[a][end] + w->rest[a][o + 2]);
        }
        add_octaves(s, a, from, end, all, n, fine);
        EACH_CELL use(COARSE, a, exact[i], poly(s, a, v)[i % VL] + fine[v][i % VL], s->err[a][b]);
        memcpy(sum, fine, sizeof sum);
        add_octaves(s, a, 0, from, all, n, sum);
        EACH_CELL use(DIRECT, a, exact[i], sum[v][i % VL], w->near[a]);
    }
    /* the depth from the blocks' ranges, and from the exact values, where only the rounding is left */
    EACH_CELL
    {
        if (i % 3) continue;
        int64_t np[6];
        Span x[AXES + 1], e[AXES + 1];
        sampleBiomeNoise(&w->bn, np, x0 + (i & TMASK) * step, y, z0 + (i >> TBITS) * step, NULL, SAMPLE_NO_BIOME | (step > 1 ? SAMPLE_NO_SHIFT : 0));
        for (int a = 0; a < AXES; a++)
        {
            x[a] = s->range[a][b / VL];
            e[a].lo = e[a].hi = SPLAT(exact_value(w, a, x0 + (i & TMASK) * step, z0 + (i >> TBITS) * step, step));
        }
        Span d = find_depth(&s->tile, x);
        if (whole(d.lo)[b % VL] > np[NP_DEPTH] || whole(d.hi)[b % VL] < np[NP_DEPTH]) used[DEPTH][D] = 9;
        d = find_depth(&s->tile, e);
        use(DEPTH, D, np[NP_DEPTH], (d.lo[0] + d.hi[0]) / 2, 2);      /* 1 is for the rounding of np */
    }
}

/* ----------------------------------------------------------------------------------------------------- cell by cell */

static int climate(const World *w, int axis, int x, int y, int z)
{
    int64_t np[6];
    sampleBiomeNoise(&w->bn, np, x, y, z, NULL, SAMPLE_NO_BIOME);
    return (int)np[axis];
}

/* Finds a place where one climate value is about as high or as low as it gets in this world. Random places are never that
   far out, but the biggest patches are */
static void extreme(const World *w, int axis, int sign, int *x, int *z)
{
    double best = -9;
    for (int i = 0; i < 20000; i++)
    {
        int r = i < 19000 ? 7499996 : (w->lb ? 2000 : 500) >> (i - 19000) / 100;
        int nx = (i < 19000 ? 0 : *x) + (int)(rnd() % (2 * r + 1)) - r, nz = (i < 19000 ? 0 : *z) + (int)(rnd() % (2 * r + 1)) - r;
        if (abs(nx) > 7499996 || abs(nz) > 7499996) continue;
        double v = sign * sampleDoublePerlin(&w->bn.climate[axis], nx, 0, nz);
        if (v > best) { best = v; *x = nx; *z = nz; }
    }
}

/* compares a tile of a biome with what every cell is: some blocks first and then the others, like for a patch */
static int compare(const Kernel *k, Scratch *s, const World *w, const Target *t, int tx, int tz, const uint64_t count[TILE], const uint64_t pass[TILE])
{
    uint64_t c[TILE] = {0}, p[TILE] = {0}, known = 0;
    int d = 0;
    k->tile_start(w, t, s, tx, tz);
    while (~known)
    {
        uint64_t want = rnd() & rnd() & rnd(), got;
        if (rnd() % 4 == 0) want = ~0ULL;
        got = k->tile_blocks(s, want & ~known, c, p);
        if (want & ~known & ~got) d++;
        known |= got;
    }
    for (int i = 0; i < TILE; i++) d += __builtin_popcountll((count[i] ^ c[i]) | (pass[i] ^ p[i]));
    return d;
}

/* places where the biomes were wrong once, because a range didn't have the value from cubiomes in it. They are very rare */
static const struct { uint64_t seed; int lb, x, y, z; } WRONG_ONCE[] = {
    {2878379498141816865ULL, 0, 6529272, 64, 887352},       /* river: W is -500.887, and the range was -537 to -501.3 */
};

/* puts something else into the memory of KERNEL_ANY, that must not matter: malloc doesn't have to give zeros. Mostly NaN */
static Scratch *spoil(Scratch *s)
{
    static int n;
    void *mem = s->mem;
    memset(s, n++ % 3 ? 0xff : n & 0xff, sizeof *s);
    s->mem = mem;
    return s;
}

int main(int argc, char **argv)
{
    static const int AXIS[] = {NP_TEMPERATURE, NP_HUMIDITY, NP_CONTINENTALNESS, NP_EROSION, NP_WEIRDNESS};
    const int worlds = argc > 1 ? atoi(argv[1]) : 100;
    state = argc > 2 ? strtoull(argv[2], NULL, 10) : 1;
    pthread_once(&rules_once, init_rules);
    check_noise();
    check_fits();
    check_pairs();
    check_terrain();
    fflush(stdout);

    const Kernel *kernels[2] = {&KERNEL_ANY, kernel()};
    Scratch *own = scratch_make(), *scratch[2] = {kernels[0]->scratch_new(), kernels[1]->scratch_new()};
    const int nk = kernels[0] == kernels[1] ? 1 : 2;
    static World w;
    static Target t, map;
    long long again = 0, cells = 0, bad = 0, pixels = 0, badpix = 0, hit = 0, tiles = 0, caves = 0, cavecells = 0, badcave = 0;
    static int seen[256];
    for (int n = 0; n < (int)(sizeof WRONG_ONCE / sizeof *WRONG_ONCE); n++)
    {
        const int x = WRONG_ONCE[n].x, y = WRONG_ONCE[n].y, z = WRONG_ONCE[n].z;
        uint64_t c0[TILE], p0[TILE];
        world_init(&w, WRONG_ONCE[n].seed, WRONG_ONCE[n].lb);
        target_init(&t, &w, cell_biome(&w, x, y, z), y);
        tile_patch_exact(&w, &t, x >> TBITS, z >> TBITS, c0, p0);
        for (int q = 0; q < nk; q++) again += compare(kernels[q], q ? scratch[q] : spoil(scratch[q]), &w, &t, x >> TBITS, z >> TBITS, c0, p0);
    }
    for (int n = 0; n < worlds; n++)
    {
        uint64_t seed = rnd();
        int lb = rnd() % 3 == 0;
        world_init(&w, seed, lb);
        for (int k = 0; k < 8; k++)
        {
            /* the tile around a random point, near the origin or anywhere in the world, and the biome that is there */
            int far = rnd() & 1, y = rnd() % 3 ? (int)(rnd() % 100) - 20 : 64, r = far ? 7499996 : 5000;
            int x = (int)(rnd() % (2 * r + 1)) - r, z = (int)(rnd() % (2 * r + 1)) - r, b = cell_biome(&w, x, y, z);
            uint64_t c0[TILE], p0[TILE];
            for (int j = 0; j < 3; j++)
            {
                /* then a biome from somewhere near it, then any biome that was seen before */
                if (j == 1) b = cell_biome(&w, x + (int)(rnd() % 201) - 100, y, z + (int)(rnd() % 201) - 100);
                if (j == 2) do b = rnd() & 255; while (!seen[b]);
                target_init(&t, &w, b, y);
                seen[b] = 1;
                int tx = (x >> TBITS) + (j ? (int)(rnd() % 3) - 1 : 0), tz = (z >> TBITS) + (j ? (int)(rnd() % 3) - 1 : 0);
                tile_patch_exact(&w, &t, tx, tz, c0, p0);
                for (int i = 0; i < TILE; i++) hit += __builtin_popcountll(p0[i]);
                for (int q = 0; q < nk; q++)
                {
                    int d = compare(kernels[q], q ? scratch[q] : spoil(scratch[q]), &w, &t, tx, tz, c0, p0);
                    if (d && bad < 20) printf("%lld%s y=%d biome %d tile %d %d: %d cells differ\n", (long long)seed, lb ? " LB" : "", y * 4, b, tx, tz, d);
                    bad += d; cells += TAREA; tiles++;
                }
            }
            /* the cave biomes, at an extreme place for half of them and at a depth where they compete with the surface */
            if (k & 1)
            {
                extreme(&w, AXIS[rnd() % 5], rnd() & 1 ? 1 : -1, &x, &z);
                y = (climate(&w, NP_DEPTH, x, 0, z) - (int)(rnd() % 14000) - 500) * 32 / 10000;
            }
            int tx = x >> TBITS, tz = z >> TBITS;
            static uint8_t id[TAREA];
            for (int i = 0; i < TAREA; i++) id[i] = cell_biome(&w, tx * TILE + (i & TMASK), y, tz * TILE + (i >> TBITS));
            for (int c = 0; c < RULES.ncave; c++)
            {
                memset(c0, 0, sizeof c0);
                for (int i = 0; i < TAREA; i++) c0[i >> TBITS] |= (uint64_t)(id[i] == RULES.cave[c].biome) << (i & TMASK);
                target_init(&t, &w, RULES.cave[c].biome, y);
                for (int i = 0; i < TILE; i++) cavecells += __builtin_popcountll(c0[i]);
                for (int q = 0; q < nk; q++)
                {
                    int d = compare(kernels[q], q ? scratch[q] : spoil(scratch[q]), &w, &t, tx, tz, c0, c0);
                    if (d && badcave < 20) printf("%lld%s y=%d cave biome %d tile %d %d: %d cells differ\n", (long long)seed, lb ? " LB" : "", y * 4, RULES.cave[c].biome, tx, tz, d);
                    badcave += d; caves++;
                }
            }
            static uint8_t out[TAREA];
            static const int STEP[3] = {1, 4, 16};
            int step = STEP[k % 3];
            check_ranges(own, &w, tx * TILE, tz * TILE, step, y);
            if (k > 2) continue;
            x = x / step * step + step / 2; z = z / step * step + step / 2;
            target_init(&map, &w, -1, y);
            for (int i = 0; i < TAREA; i++)
                id[i] = sampleBiomeNoise(&w.bn, NULL, x + (i & TMASK) * step, y, z + (i >> TBITS) * step, NULL, step > 1 ? SAMPLE_NO_SHIFT : 0);
            for (int q = 0; q < nk; q++)
            {
                kernels[q]->tile_biomes(&w, &map, q ? scratch[q] : spoil(scratch[q]), x, z, step, out);
                for (int i = 0; i < TAREA; i++)
                {
                    if (id[i] != out[i] && badpix++ < 20) printf("map %lld%s y=%d step %d: %d %d is %d, not %d\n", (long long)seed, lb ? " LB" : "", y * 4, step, x + (i & TMASK) * step, z + (i >> TBITS) * step, id[i], out[i]);
                    pixels++;
                }
            }
        }
    }
    static const char *NAMES[STEPS] = {"blocks", "polynomials of all coarse octaves", "and the fine ones", "polynomials of the coarsest octaves", "all octaves", "depth, only rounding"};
    printf("values from cubiomes in their ranges, 0 is the middle and 1 the end:\n%36s %8s %8s %8s %8s %8s\n", "", "T", "H", "C", "E", "W");
    for (int i = 0; i < STEPS; i++)
    {
        printf("  %-34s", NAMES[i]);
        for (int a = 0; a <= AXES; a++)
        {
            if (i == DEPTH ? a == D : a < AXES) printf(" %8.3f", used[i][a]);
            if (used[i][a] > 1) { printf(" WRONG"); problems++; }
        }
        printf("\n");
    }
    int kinds = 0;
    for (int i = 0; i < 256; i++) kinds += seen[i];
    printf("%lld tiles, %lld cells, %lld of them in the measured biome (%d biomes): %lld differences\n", tiles, cells, hit, kinds, bad);
    printf("%d tiles that were wrong once: %lld differences\n", (int)(sizeof WRONG_ONCE / sizeof *WRONG_ONCE), again);
    printf("%lld tiles for a cave biome, %lld cells of it: %lld differences\n", caves, cavecells, badcave);
    printf("%lld map pixels: %lld differences\n", pixels, badpix);
    if (problems) printf("%d of the numbers or ranges above are WRONG\n", problems);
    return problems || again || bad || badcave || badpix;
}
