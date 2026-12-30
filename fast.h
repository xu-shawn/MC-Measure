/* fast.h: the biomes of whole tiles of 1:4 cells, see fast.c and tile.c */
#ifndef FAST_H
#define FAST_H

#include "generator.h"

#define VERSION MC_26_4   /* the biomes to measure, the same in 26.4.1 */

#define TILE 64
#define TBITS 6
#define TMASK 63
#define TAREA (TILE * TILE)
#define AXES 5            /* the climate values without the depth */

/* One octave of one of a noise's two halves. The noises are only sampled on a plane, so the two gradients above and
   below it at a lattice point add up to one plane: value = g[0] * dx + g[1] * dz + g[2], where g is the sum of an entry
   of g0 and one of g1. q: where those are, in bytes, for the numbers in p. It goes on after 256 to save the wrapping */
typedef struct
{
    const uint8_t *p;
    double f, ox, oz;
    int k;
    float amp;
    float g0[16][4], g1[16][4];
    uint8_t q[256 + 32];
} Octave;

/* An octave of the shift noise, with the planes of all its lattice points: they are at t[0][.][at[0][l] + r] + t[1][.][at[1][l] + r],
   where l is the lattice line and r the place on it. The coefficients are along the line, across it, and the rest */
typedef struct
{
    double f, line, run;
    uint8_t at[2][256];
    float t[2][3][256 + 8];
} Shift;

/* The octaves of a climate value that are replaced by polynomials, for one distance between cells: the ones below coarse with
   nodes h cells apart, and the ones from there to end with 4. slack: the most that these polynomials and what is added to
   them can be off from cubiomes by rounding, without the ones from coarse on and with them */
typedef struct { int h, coarse, end; float slack[2]; } Fit;

typedef struct
{
    int lb;
    uint64_t seed, sha;
    BiomeNoise bn;
    Octave oct[AXES][18];
    Shift shx[6], shz[6];
    int noct[AXES];
    Fit fit[3][AXES];           /* for cells next to each other, 4 apart and 16 apart */
    float rest[AXES][20];       /* the most the octaves from this one on can add up to */
    float near[AXES];           /* how close to an edge the sum of all octaves in tile.c is certain, see world_init */
} World;

void world_init(World *w, uint64_t seed, int lb);
/* the biome of a 1:4 cell and of a block, straight from cubiomes */
int cell_biome(const World *w, int x, int y, int z);
int block_biome(const World *w, int x, int y, int z);

#define BANDS 2700  /* combinations of ranges of temperature, humidity, erosion and weirdness, 5 x 5 x 7 x 15 at most */

/* What to look for: a biome and the rivers it bridges, or every biome if biome is -1. The climate is cut into bands at the
   ne edges in e, where something changes. ax: the climate values that matter besides continentalness, in the order they
   are tried. A combination of bands of them is a number: ((band of ax[0]) * (ne[ax[1]] + 1) + band of ax[1]) * ...
   known[k]: what a cell is by its bands of the first k + 1 values, or 255 if that takes more values
   row: what a cell is by the bands of all n values, a byte for every band of continentalness
   For a biome 2 is the biome, 1 a river it bridges, 0 the rest. leaf: the cave it is, or -1 */
typedef struct
{
    int biome, leaf, bridge, cross[4];
    int n, ax[4], ne[AXES];
    float e[AXES][16];
    uint8_t known[4][BANDS];
    uint64_t row[BANDS];
} Plan;

/* depth: whether there can be caves at this height, d0: the depth there without the terrain */
typedef struct { const Plan *p; int biome, y, depth; float d0; } Target;

void target_init(Target *t, const World *w, int biome, int y);

typedef struct Scratch Scratch;
Scratch *scratch_new(void);
void scratch_free(Scratch *s);

/* Starts a tile. After that tile_blocks finds out what the cells in some of its blocks of 8 x 8 are, a bit per block. Bit x
   of row z is set in count for the cells that count, and in pass for those that belong to the patch (these and the
   bridged ones). It returns the blocks it has written, all of those and others that were quick to find out as well */
void tile_start(const World *w, const Target *t, Scratch *s, int tx, int tz);
uint64_t tile_blocks(Scratch *s, uint64_t blocks, uint64_t count[TILE], uint64_t pass[TILE]);
/* the biomes of TILE x TILE pixels from cell x0 z0 on, step cells apart (no local distortion if that is more than 1) */
void tile_biomes(const World *w, const Target *t, Scratch *s, int x0, int z0, int step, uint8_t out[TAREA]);
/* the same without the fast path */
void tile_patch_exact(const World *w, const Target *t, int tx, int tz, uint64_t count[TILE], uint64_t pass[TILE]);

#endif
