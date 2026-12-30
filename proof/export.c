/* export.c: prints the tables of the C sources as Lean definitions, see the Makefile here. It includes the sources like
   check.c does, so these are the numbers that the compiler sees and that build_rules, plan_init and terrain_init make. */
#include "../fast.c"
#undef KERNEL
#define KERNEL KERNEL_ANY
#include "../tile.c"
const Kernel KERNEL_AVX2;      /* not used here */

static void tree(void)
{
    enum { N = sizeof(btree264_nodes) / sizeof(uint64_t), P = sizeof(btree264_param) / sizeof(btree264_param[0]) };
    printf("/-- `btree264_order` -/\ndef order : Nat := %d\n", btree264_order);
    printf("/-- `btree264_steps` -/\ndef steps : List Nat := [");
    for (size_t i = 0; i < sizeof(btree264_steps) / sizeof(uint32_t); i++) printf("%s%u", i ? ", " : "", btree264_steps[i]);
    printf("]\n/-- how many entries `btree264_nodes` has -/\ndef len : Nat := %d\n", N);
    printf("/-- `btree264_param` -/\ndef param : List (Int × Int) := [");
    for (int i = 0; i < P; i++) printf("%s(%d, %d)", i ? i % 6 ? ", " : ",\n  " : "\n  ", btree264_param[i][0], btree264_param[i][1]);
    printf("]\n/-- `btree264_nodes`, in rows of 64 -/\ndef nodeRows : List (List Nat) := [");
    for (int i = 0; i < N; i++)
        printf("%s0x%016llX", i % 64 ? i % 64 % 5 ? ", " : ",\n   " : i ? "],\n  [" : "\n  [", (unsigned long long)btree264_nodes[i]);
    printf("]]\n");
}

/* a number that isn't negative, as a fraction: (n, k) is n / 2^k */
static void number(double x)
{
    int k = 0;
    while (x != floor(x)) { x *= 2; k++; }
    printf("(%.0f, %d)", x, k);
}

/* what world_init makes that is the same for all seeds, for cells next to each other */
static void worlds(void)
{
    printf("\n/-- The noises, for normal worlds and for large biomes. For every climate value and then for the shift: the octaves, `near`, and `h`, `coarse`,\n");
    printf("`end`, `slack` of `fit[0]`, and `rest`. An octave is `lacunarity`, `bn->amp`, `f` in both halves, and its amplitude in `octave_init` or\n");
    printf("`shift_init`. `(n, k)` is n / 2^k -/\n");
    printf("def worlds : List (List (List (List (Nat × Nat)) × (Nat × Nat) × (Nat × Nat × Nat) × ((Nat × Nat) × (Nat × Nat)) × List (Nat × Nat))) := [");
    for (int lb = 0; lb < 2; lb++)
    {
        World *w = malloc(sizeof *w);
        world_init(w, 1, lb);
        for (int a = 0; a <= AXES; a++)
        {
            const DoublePerlinNoise *n = &w->bn.climate[a < AXES ? NP[a] : NP_SHIFT];
            printf("%s([", a ? ",\n  " : lb ? "],\n  [" : "\n  [");
            for (int i = 0; i < n->octA.octcnt; i++)
            {
                const PerlinNoise *p = &n->octA.octaves[i];
                printf("%s", i ? ",\n    [" : "[");
                number(p->lacunarity); printf(", ");
                number(w->bn.amp[a < AXES ? NP[a] : NP_SHIFT][i]); printf(", ");
                number(a < AXES ? w->oct[a][2 * i].f : w->shx[2 * i].f); printf(", ");
                number(a < AXES ? w->oct[a][2 * i + 1].f : w->shx[2 * i + 1].f); printf(", ");
                number(p->amplitude * n->amplitude * (a < AXES ? 10000 : 4)); printf("]");
                /* both halves have the same amplitudes, and the shift in z has the same numbers as the one in x */
                const PerlinNoise *q = &n->octB.octaves[i];
                if (q->amplitude != p->amplitude || q->lacunarity != p->lacunarity) exit(1);
                if (a == AXES && (w->shz[2 * i].f != w->shx[2 * i].f || w->shz[2 * i + 1].f != w->shx[2 * i + 1].f)) exit(1);
                if (a < AXES && (w->oct[a][2 * i].amp != (float)(p->amplitude * n->amplitude * 10000) || w->oct[a][2 * i + 1].amp != w->oct[a][2 * i].amp)) exit(1);
            }
            if (a == AXES) { printf("], (0, 0), (0, 0, 0), ((0, 0), (0, 0)), [])"); break; }
            const Fit *f = &w->fit[0][a];
            printf("],\n    "); number(w->near[a]); printf(", (%d, %d, %d), (", f->h, f->coarse, f->end);
            number(f->slack[0]); printf(", "); number(f->slack[1]); printf("),\n    [");
            for (int i = 0; i <= w->noct[a]; i++) { if (i) printf(", "); number(w->rest[a][i]); }
            printf("])");
        }
        free(w);
    }
    printf("]]\n");
}

/* the same for one that can be negative */
static void any_number(double x)
{
    int k = 0;
    while (x != floor(x)) { x *= 2; k++; }
    printf("(%.0f, %d)", x + 0.0, k);
}

/* the terrain in cubiomes and what terrain_init makes from it */
static void terrain(void)
{
    BiomeNoise *bn = malloc(sizeof *bn);
    initBiomeNoise(bn, VERSION);
    const SplineStack *ss = &bn->ss;
    if (bn->sp != ss->stack) exit(1);
    printf("/-- `bn->ss.stack`: what every spline goes over (`typ`), and its points: `loc`, `der`, and what is there. That is a constant, `(0, v)`, or a spline, `(1, i)` for\n");
    printf("number `i`. `(n, k)` is n / 2^k -/\n");
    printf("def splines : List (Nat × List ((Int × Nat) × (Int × Nat) × Nat × (Int × Nat))) := [");
    for (int i = 0; i < ss->len; i++)
    {
        const Spline *sp = &ss->stack[i];
        printf("%s(%d, [", i ? ",\n  " : "\n  ", sp->typ);
        for (int k = 0; k < sp->len; k++)
        {
            const Spline *v = sp->val[k];
            printf("%s(", k ? ", " : ""); any_number(sp->loc[k]); printf(", "); any_number(sp->der[k]);
            if (v->len == 1) { printf(", 0, "); any_number(((const FixSpline *)v)->val); }
            else printf(", 1, (%d, 0)", (int)(v - ss->stack));
            printf(")");
        }
        printf("])");
    }
    const Terrain *t = &RULES.land;
    printf("]\n/-- `RULES.land.at`, without the places that aren't used -/\ndef places : List (Int × Nat) := [");
    for (int i = 0; i < RIDGES; i++) { if (i) printf(", "); any_number(t->at[i]); }
    printf("]\n/-- `RULES.land.c` and `RULES.land.e`: `at` and `of` -/\ndef knots : List (List ((Int × Nat) × Nat)) := [");
    for (int i = -1; i < t->c.n; i++)
    {
        const Knots *k = i < 0 ? &t->c : &t->e[i];
        printf("%s[", i < 0 ? "\n  " : ",\n  ");
        for (int j = 0; j < k->n; j++) { printf("%s(", j ? ", " : ""); any_number(k->at[j]); printf(", %d)", k->of[j]); }
        printf("]");
        for (int j = k->n; k->n && j < PLACES; j++) if (k->at[j] != FAR) exit(1);
    }
    for (int j = RIDGES; j < PLACES; j++) if (t->at[j] != FAR) exit(1);
    printf("]\n/-- `RULES.land.curve`: `deg`, `c` and `turn` -/\n");
    printf("def curves : List (Nat × List (List (Int × Nat)) × List ((Int × Nat) × (Int × Nat))) := [");
    for (int k = 0; k < t->ncurve; k++)
    {
        const Curve *v = &t->curve[k];
        printf("%s(%d, [", k ? ",\n  " : "\n  ", v->deg);
        for (int i = 0; i <= RIDGES; i++)
        {
            printf("%s[", i ? ",\n    " : "");
            for (int m = 0; m < 7; m++) { if (m) printf(", "); any_number(v->c[i][m]); }
            printf("]");
        }
        printf("],\n   [");
        for (int i = 0; i < v->turns; i++) { printf("%s(", i ? ", " : ""); any_number(v->turn[i][0]); printf(", "); any_number(v->turn[i][1]); printf(")"); }
        printf("])");
    }
    printf("]\n/-- `RULES.land.hi` -/\ndef highest : Int × Nat := "); any_number(t->hi); printf("\n");
    free(bn);
}

int main(int argc, char **argv)
{
    pthread_once(&rules_once, init_rules);
    printf("/- Made by export.c from the C sources, don't change it by hand. `make tables` makes it again. -/\n");
    printf("set_option maxRecDepth 100000\n\nnamespace MeasureProof.Tables\n\n");
    if (argc > 1) { terrain(); printf("\nend MeasureProof.Tables\n"); return 0; }
    tree();
    const Rules *r = &RULES;
    printf("\n/-- `RULES.e`: the edges of the surface biomes' climate, for temperature, humidity, continentalness, erosion, weirdness -/\n");
    printf("def edges : List (List Int) := [");
    for (int a = 0; a < AXES; a++)
    {
        printf("%s[", a ? ", " : "");
        for (int k = 0; k < r->ne[a]; k++) printf("%s%.0f", k ? ", " : "", r->e[a][k]);
        printf("]");
    }
    printf("]\n/-- `RULES.lo` and `RULES.hi` -/\ndef ends : List (Int × Int) := [");
    for (int a = 0; a < AXES; a++) printf("%s(%.0f, %.0f)", a ? ", " : "", r->lo[a], r->hi[a]);
    printf("]\n/-- `RULES.cave`: the biome and the ranges of the five climate values and the depth -/\ndef caves : List (Nat × List (Int × Int)) := [");
    for (int k = 0; k < r->ncave; k++)
    {
        printf("%s(%d, [", k ? ",\n  " : "\n  ", r->cave[k].biome);
        for (int a = 0; a <= AXES; a++) printf("%s(%.0f, %.0f)", a ? ", " : "", r->cave[k].lo[a], r->cave[k].hi[a]);
        printf("])");
    }
    printf("]\n/-- `RULES.lut`: the surface biome in every band of temperature, humidity, erosion and weirdness (the lists), and of\n");
    printf("continentalness (a byte each, the first one is the lowest) -/\ndef lut : List (List (List (List Nat))) := [");
    for (int t = 0; t <= r->ne[T]; t++)
    for (int h = 0; h <= r->ne[H]; h++)
    for (int e = 0; e <= r->ne[E]; e++)
    for (int w = 0; w <= r->ne[W]; w++)
    {
        if (!w) printf("%s", !e ? !h ? !t ? "\n  [[[" : "]]],\n  [[[" : "]],\n   [[" : "],\n    [");
        printf("%s0x", !w ? "" : w % 6 ? ", " : ",\n     ");
        for (int c = r->ne[C]; c >= 0; c--) printf("%02X", r->lut[lut_index(r, t, h, e, w, c)]);
    }
    printf("]]]]\n/-- the biomes that bridge across rivers, `BRIDGE`, each with its `cross` from `plan_init` -/\ndef bridges : List (Nat × List Nat) := [");
    for (int b = 0, n = 0; b < 256; b++)
    {
        if (!BRIDGE[b]) continue;
        const int *c = plan_for(b)->cross;
        printf("%s(%d, [%d, %d, %d, %d])", n ? n % 5 ? ", " : ",\n  " : "\n  ", b, c[0], c[1], c[2], c[3]);
        n++;
    }
    printf("]\n/-- `OFF` in tile.c, in 1/100000 -/\ndef off : List (List Nat) := [");
    for (int i = 0; i < 8; i++)
        for (int k = 0; k < 32; k++) printf("%s%.0f", k ? k % 20 ? ", " : ",\n   " : i ? "],\n  [" : "\n  [", OFF[i][k]);
    printf("]]\n");
    worlds();
    printf("\nend MeasureProof.Tables\n");
    return 0;
}
