/* tile.h: what fast.c and tile.c share */
#ifndef TILE_H
#define TILE_H

#include "fast.h"

#define FAR 1e8f                /* more than any climate value */

enum { T, H, C, E, W, D };      /* temperature, humidity, continentalness, erosion, weirdness, and the depth after them */

/* A cave biome's climate, whole numbers like in the game: a value belongs to it from lo up to but not including hi. For
   the depth it can be a single number, then lo and hi are the same */
typedef struct { float lo[AXES + 1], hi[AXES + 1]; int biome; } Leaf;

#define CAVES 8

/* What decides which of two biomes 0 and 1 is closer: the square of the distance to 1 minus the one to 0, in every climate
   value where their ranges are different. Where both ranges reach, from..to, that is 0. Below and above it only goes away
   from 0 the further it gets, or if they don't have a shared part it goes only one way everywhere.
   Depth is not in the list. For two caves it is the same there, but the surface biomes are at 0 and at 10000. Against a
   cave at one depth over 10000 that only goes one way too, and against a range around 5000 it goes towards peak at
   4999 and 5000, where it is 5000^2 from the surface, and back. check.c tries out all of this */
typedef struct { int axis; float l0, h0, l1, h1, from, to; } Side;
typedef struct { int n, axes; float peak; Side side[AXES]; } Pair;     /* axes: a bit for each in the list */

/* The terrain's height is a spline over continentalness, of splines over erosion, of curves over the ridges, a value made
   from weirdness. The first two only have derivatives of 0. A curve is one polynomial between each two of the RIDGES
   places, c[i] is the one below at[i] in powers of the distance to at[i - 1] (for the first one to at[0]). Where it turns
   around between places is in turn, with the height there. Constants are curves too. hi: the highest number of all */
#define RIDGES 9
#define RIDGES_MIN -8.0f /* the ridges are never lower: -1 at a weirdness of 0, 1 at 2/3, and -6 at 3, that no noise can reach */
#define PLACES 16        /* there is room for more, with FAR in the rest */
#define CURVES 40
typedef struct { float c[RIDGES + 1][7]; int deg, turns; float turn[6][2]; } Curve;
typedef struct { int n; float at[PLACES]; uint8_t of[PLACES]; } Knots;      /* of: the numbers of the splines or curves there */
typedef struct { Knots c, e[16]; float at[PLACES], hi; int ncurve; Curve curve[CURVES]; } Terrain;

typedef struct
{
    int ne[AXES];                   /* the edges inside the surface biomes' climate, and the ends of it */
    float e[AXES][16], lo[AXES], hi[AXES];
    int ncave, cave_axis[AXES];     /* the cave biomes, and whether a value makes a difference between them */
    Leaf cave[CAVES];
    Pair pair[CAVES + 1][CAVES + 1];        /* how they compare to each other, the first one stands for the surface biomes */
    Terrain land;
    uint8_t *lut;                   /* the surface biome by band: t h e w c */
} Rules;

extern Rules RULES;

/* what cubiomes says about a cell: 2 the biome, 1 a river it bridges, 0 anything else. And about a pixel of a map */
int exact_state(const World *w, const Target *t, int x, int z);
int exact_pixel(const World *w, const Target *t, int x, int z, int step);
/* one of the climate values there times 10000, any but the depth, before it is rounded towards 0 */
float exact_value(const World *w, int axis, int x, int z, int step);

/* tile.c is compiled once for every kind of processor, this is what each of them has */
typedef struct
{
    Scratch *(*scratch_new)(void);
    void (*scratch_free)(Scratch *s);
    void (*tile_start)(const World *w, const Target *t, Scratch *s, int tx, int tz);
    uint64_t (*tile_blocks)(Scratch *s, uint64_t blocks, uint64_t count[TILE], uint64_t pass[TILE]);
    void (*tile_biomes)(const World *w, const Target *t, Scratch *s, int x0, int z0, int step, uint8_t out[TAREA]);
} Kernel;

#endif
