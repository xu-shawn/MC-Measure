/* fast.h: the biomes of whole tiles of 1:4 cells, see fast.c */
#ifndef FAST_H
#define FAST_H

#include "generator.h"

#define VERSION MC_26_4   /* the biomes to measure, the same in 26.4.1 */

#define TILE 64
#define TBITS 6
#define TMASK 63
#define TAREA (TILE * TILE)

/* one octave of one of a noise's two halves. The noises are only sampled on a plane, so the two gradients above and
   below it at a lattice point add up to one plane: value = g[0] * dx + g[1] * dz + g[2] */
typedef struct
{
    const uint8_t *p;
    double f, ox, oz;
    int k;
    float g0[16][4], g1[16][4];
} Octave;

typedef struct
{
    int lb;
    uint64_t seed, sha;
    BiomeNoise bn;
    Octave oct[5][18], shx[6], shz[6];
    int noct[5];
    float max[5], rest;     /* the most each climate value can be, and what the fine octaves of continentalness can add */
} World;

void world_init(World *w, uint64_t seed, int lb);
/* the biome of a 1:4 cell and of a block, straight from cubiomes */
int cell_biome(const World *w, int x, int y, int z);
int block_biome(const World *w, int x, int y, int z);

#define BANDS 2560  /* combinations of ranges of temperature, humidity, erosion and weirdness, 5 x 5 x 7 x 14 at most */

/* What to look for: a biome at a height and the rivers it bridges, or every biome if biome is -1.
   ax: the climate values that matter, in the order they are tried, with the ne edges in e where something changes
   alive: whether anything is left after the first 1, 2, 3 of them, by the ranges they are in
   row: what a cell is by the ranges of all of them, a byte for every range of continentalness. kind: the same if that
   makes no difference, or 255. For a biome 2 is the biome, 1 a river it bridges, 0 the rest
   leaf, adv: for a cave biome, its box and how far it can be from it and still win */
typedef struct
{
    const struct Rules *r;
    int biome, y, map, depth, leaf, bridge, cross[4];
    float d0, adv;
    int n, ax[4], ne[5];
    float e[5][16];
    uint8_t alive[3][BANDS], kind[BANDS];
    uint64_t row[BANDS];
} Target;

void target_init(Target *t, const World *w, int biome, int y);

typedef struct Scratch Scratch;
Scratch *scratch_new(void);
void scratch_free(Scratch *s);

/* bit x of row z: the cells of the tile that count, and those that belong to the patch (these and the bridged ones) */
void tile_patch(const World *w, const Target *t, Scratch *s, int tx, int tz, uint64_t count[TILE], uint64_t pass[TILE]);
/* the biomes of TILE x TILE pixels from cell x0 z0 on, step cells apart (no local distortion if that is more than 1) */
void tile_biomes(const World *w, const Target *t, Scratch *s, int x0, int z0, int step, uint8_t out[TAREA]);
/* the same without the fast path */
void tile_patch_exact(const World *w, const Target *t, int tx, int tz, uint64_t count[TILE], uint64_t pass[TILE]);

#endif
