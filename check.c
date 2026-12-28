/* check.c: compares the fast path (fast.c) with cubiomes cell by cell on random tiles of random worlds, run it with
   make check. It should end with 0 differences, whatever the PC and the compiler. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "fast.h"

static uint64_t state;

static uint64_t rnd(void)
{
    uint64_t z = state += 0x9e3779b97f4a7c15ULL;
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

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

int main(int argc, char **argv)
{
    static const int CAVES[] = {dripstone_caves, lush_caves, deep_dark, sulfur_caves, ice_caves};
    static const int AXIS[] = {NP_TEMPERATURE, NP_HUMIDITY, NP_CONTINENTALNESS, NP_EROSION, NP_WEIRDNESS};
    int worlds = argc > 1 ? atoi(argv[1]) : 100;
    state = argc > 2 ? strtoull(argv[2], NULL, 10) : 1;
    static World w;
    static Target t, map;
    Scratch *s = scratch_new();
    long long cells = 0, bad = 0, pixels = 0, badpix = 0, hit = 0, tiles = 0, caves = 0, cavecells = 0, badcave = 0;
    static int seen[2][256];
    for (int n = 0; n < worlds; n++)
    {
        uint64_t seed = rnd();
        int mc = n & 1 ? MC_26_4 : MC_26_3, lb = rnd() % 3 == 0;
        world_init(&w, mc, seed, lb);
        for (int k = 0; k < 8; k++)
        {
            /* the tile around a random point, near the origin or anywhere in the world, and the biome that is there */
            int far = rnd() & 1, y = rnd() % 3 ? (int)(rnd() % 100) - 20 : 64, r = far ? 7499996 : 5000;
            int x = (int)(rnd() % (2 * r + 1)) - r, z = (int)(rnd() % (2 * r + 1)) - r, b = cell_biome(&w, x, y, z);
            uint64_t c0[TILE], p0[TILE], c1[TILE], p1[TILE];
            for (int j = 0; j < 3; j++)
            {
                /* then a biome from somewhere near it, then any biome that was seen before */
                if (j == 1) b = cell_biome(&w, x + (int)(rnd() % 201) - 100, y, z + (int)(rnd() % 201) - 100);
                if (j == 2) do b = rnd() & 255; while (!seen[n & 1][b]);
                target_init(&t, &w, b, y);
                seen[n & 1][b] = 1;
                int tx = (x >> TBITS) + (j ? (int)(rnd() % 3) - 1 : 0), tz = (z >> TBITS) + (j ? (int)(rnd() % 3) - 1 : 0);
                tile_patch_exact(&w, &t, tx, tz, c0, p0);
                tile_patch(&w, &t, s, tx, tz, c1, p1);
                int d = 0;
                for (int i = 0; i < TILE; i++) { d += __builtin_popcountll((c0[i] ^ c1[i]) | (p0[i] ^ p1[i])); hit += __builtin_popcountll(p0[i]); }
                if (d && bad < 20) printf("%lld%s %s y=%d biome %d tile %d %d: %d cells differ\n", (long long)seed, lb ? " LB" : "", n & 1 ? "26.4" : "26.3", y * 4, b, tx, tz, d);
                bad += d; cells += TAREA; tiles++;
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
            for (int c = 0; c < (n & 1 ? 5 : 4); c++)
            {
                int d = 0;
                target_init(&t, &w, CAVES[c], y);
                tile_patch(&w, &t, s, tx, tz, c1, p1);
                for (int i = 0; i < TAREA; i++)
                {
                    int is = id[i] == CAVES[c];
                    cavecells += is;
                    d += is != (int)(c1[i >> TBITS] >> (i & TMASK) & 1) || is != (int)(p1[i >> TBITS] >> (i & TMASK) & 1);
                }
                if (d && badcave < 20) printf("%lld%s %s y=%d cave biome %d tile %d %d: %d cells differ\n", (long long)seed, lb ? " LB" : "", n & 1 ? "26.4" : "26.3", y * 4, CAVES[c], tx, tz, d);
                badcave += d; caves++;
            }
            if (k > 1) continue;
            static uint8_t out[TAREA];
            static const int STEP[3] = {1, 4, 16};
            int step = STEP[rnd() % 3];
            x = x / step * step + step / 2; z = z / step * step + step / 2;
            target_init(&map, &w, -1, y);
            tile_biomes(&w, &map, s, x, z, step, out);
            for (int i = 0; i < TAREA; i++)
            {
                int id = sampleBiomeNoise(&w.bn, NULL, x + (i & TMASK) * step, y, z + (i >> TBITS) * step, NULL, step > 1 ? SAMPLE_NO_SHIFT : 0);
                if (id != out[i] && badpix++ < 20) printf("map %lld%s %s y=%d step %d: %d %d is %d, not %d\n", (long long)seed, lb ? " LB" : "", n & 1 ? "26.4" : "26.3", y * 4, step, x + (i & TMASK) * step, z + (i >> TBITS) * step, id, out[i]);
                pixels++;
            }
        }
    }
    int kinds = 0;
    for (int i = 0; i < 512; i++) kinds += seen[i >> 8][i & 255];
    printf("%lld tiles, %lld cells, %lld of them in the measured biome (%d biomes in both versions): %lld differences\n", tiles, cells, hit, kinds, bad);
    printf("%lld tiles for a cave biome, %lld cells of it: %lld differences\n", caves, cavecells, badcave);
    printf("%lld map pixels: %lld differences\n", pixels, badpix);
    scratch_free(s);
    return bad || badcave || badpix;
}
