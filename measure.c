#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <pthread.h>

#ifdef _WIN32
#include <direct.h>
#define make_dir(p) _mkdir(p)
#else
#include <unistd.h>
#include <sys/stat.h>
#define make_dir(p) mkdir(p, 0755)
#endif

#include "fast.h"
#include "png.h"
#include "font.h"

#define THREADS 0
#define BG_COLOR 0x000000
#define SIDE_TEXT VERTICAL
#define MAX_CELLS 300000000LL
#define IMG_MAX 8192
#define IMG_PAD 64
#define AHEAD 256           /* lines of a batch to read ahead */
#define HELD 200000         /* tiles in memory (1.6 KB each) at which no further line is started until one is done */
#define RESULTS_FILE "measure_results.txt"
#define IMG_DIR "images"

static const char *BIOME_NAMES[256] = {
    /* surface biomes, sampled at y=256 */
    [ocean] = "Ocean",
    [plains] = "Plains",
    [desert] = "Desert",
    [windswept_hills] = "Windswept Hills",
    [forest] = "Forest",
    [taiga] = "Taiga",
    [swamp] = "Swamp",
    [river] = "River",
    [frozen_ocean] = "Frozen Ocean",
    [frozen_river] = "Frozen River",
    [snowy_plains] = "Snowy Plains",
    [mushroom_fields] = "Mushroom Fields",
    [beach] = "Beach",
    [jungle] = "Jungle",
    [sparse_jungle] = "Sparse Jungle",
    [deep_ocean] = "Deep Ocean",
    [stony_shore] = "Stony Shore",
    [snowy_beach] = "Snowy Beach",
    [birch_forest] = "Birch Forest",
    [dark_forest] = "Dark Forest",
    [snowy_taiga] = "Snowy Taiga",
    [old_growth_pine_taiga] = "Old Growth Pine Taiga",
    [windswept_forest] = "Windswept Forest",
    [savanna] = "Savanna",
    [savanna_plateau] = "Savanna Plateau",
    [badlands] = "Badlands",
    [wooded_badlands] = "Wooded Badlands",
    [warm_ocean] = "Warm Ocean",
    [lukewarm_ocean] = "Lukewarm Ocean",
    [cold_ocean] = "Cold Ocean",
    [deep_lukewarm_ocean] = "Deep Lukewarm Ocean",
    [deep_cold_ocean] = "Deep Cold Ocean",
    [deep_frozen_ocean] = "Deep Frozen Ocean",
    [sunflower_plains] = "Sunflower Plains",
    [windswept_gravelly_hills] = "Windswept Gravelly Hills",
    [flower_forest] = "Flower Forest",
    [ice_spikes] = "Ice Spikes",
    [old_growth_birch_forest] = "Old Growth Birch Forest",
    [old_growth_spruce_taiga] = "Old Growth Spruce Taiga",
    [windswept_savanna] = "Windswept Savanna",
    [eroded_badlands] = "Eroded Badlands",
    [bamboo_jungle] = "Bamboo Jungle",
    [meadow] = "Meadow",
    [grove] = "Grove",
    [snowy_slopes] = "Snowy Slopes",
    [jagged_peaks] = "Jagged Peaks",
    [frozen_peaks] = "Frozen Peaks",
    [stony_peaks] = "Stony Peaks",
    [mangrove_swamp] = "Mangrove Swamp",
    [cherry_grove] = "Cherry Grove",
    [pale_garden] = "Pale Garden",
    [dappled_forest] = "Dappled Forest",

    /* cave biomes, sampled at a specified depth */
    [dripstone_caves] = "Dripstone Caves",
    [lush_caves] = "Lush Caves",
    [deep_dark] = "Deep Dark",
    [sulfur_caves] = "Sulfur Caves",
    [ice_caves] = "Ice Caves",
};

/* default cubiomes viewer colors */
static const uint32_t COLORS[256] = {
    [ocean] = 0x000070,
    [plains] = 0x8db360,
    [desert] = 0xfa9418,
    [windswept_hills] = 0x606060,
    [forest] = 0x056621,
    [taiga] = 0x0b6a5f,
    [swamp] = 0x07f9b2,
    [river] = 0x0000ff,
    [frozen_ocean] = 0x7070d6,
    [frozen_river] = 0xa0a0ff,
    [snowy_plains] = 0xffffff,
    [mushroom_fields] = 0xff00ff,
    [beach] = 0xfade55,
    [jungle] = 0x507b0a,
    [sparse_jungle] = 0x60930f,
    [deep_ocean] = 0x000030,
    [stony_shore] = 0xa2a284,
    [snowy_beach] = 0xfaf0c0,
    [birch_forest] = 0x307444,
    [dark_forest] = 0x40511a,
    [snowy_taiga] = 0x31554a,
    [old_growth_pine_taiga] = 0x596651,
    [windswept_forest] = 0x5b7352,
    [savanna] = 0xbdb25f,
    [savanna_plateau] = 0xa79d64,
    [badlands] = 0xd94515,
    [wooded_badlands] = 0xb09765,
    [warm_ocean] = 0x0000ac,
    [lukewarm_ocean] = 0x000090,
    [cold_ocean] = 0x202070,
    [deep_lukewarm_ocean] = 0x000040,
    [deep_cold_ocean] = 0x202038,
    [deep_frozen_ocean] = 0x404090,
    [sunflower_plains] = 0xb5db88,
    [windswept_gravelly_hills] = 0x888888,
    [flower_forest] = 0x2d8e49,
    [ice_spikes] = 0xb4dcdc,
    [old_growth_birch_forest] = 0x589c6c,
    [old_growth_spruce_taiga] = 0x818e79,
    [windswept_savanna] = 0xe5da87,
    [eroded_badlands] = 0xff6d3d,
    [bamboo_jungle] = 0x849500,
    [meadow] = 0x60a445,
    [grove] = 0x47726c,
    [snowy_slopes] = 0xc4c4c4,
    [jagged_peaks] = 0xdcdcc8,
    [frozen_peaks] = 0xb0b3ce,
    [stony_peaks] = 0x7b8f74,
    [mangrove_swamp] = 0x2ccc8e,
    [cherry_grove] = 0xff91c8,
    [pale_garden] = 0x696d95,
    [dappled_forest] = 0xdf6827,
    [dripstone_caves] = 0x4e3012,
    [lush_caves] = 0x283c00,
    [deep_dark] = 0x031f29,
    [sulfur_caves] = 0xc8d232,
    [ice_caves] = 0x37c5c8,
};

/* One tile of a patch: the cells that count, the cells that connect (these and bridged rivers), and those reached so far.
   known: the blocks of 8 x 8 cells where that is known, a bit for each. Until then all cells of a block connect
   in: cells just outside its four sides that were reached and have to be continued from, a bit per cell */
typedef struct { int tx, tz; uint8_t queued, running, ready; uint64_t known, in[4], count[TILE], pass[TILE], vis[TILE]; } Tile;

enum { NORTH, SOUTH, WEST, EAST };

/* one measurement: what was asked, the state of the flood fill, and the result */
typedef struct
{
    char name[64];      /* the seed as it was given */
    uint64_t seed;
    int bx, bz, by, lb, yset, img, ring, box, bad;
    World *w;
    Target *t;
    int target, capped, started, done;
    long long count;
    int x0, z0, x1, z1;
    Tile **tiles;
    int *hash;
    size_t ntiles, tcap, hcap;
    Tile **queue;
    size_t qhead, qn, qcap;
    int busy;
} Patch;

/* The worker threads live as long as the program. They take, in this order: a part of an image, a tile of the earliest
   measurement that has one waiting, or the next line of the batch. Everything below is protected by the lock */
static pthread_mutex_t lock = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t work = PTHREAD_COND_INITIALIZER, finished = PTHREAD_COND_INITIALIZER;
static Patch *lines[AHEAD];
static size_t line_first, line_next, line_end, held;
static void (*par_fn)(void *arg, int i);
static void *par_arg;
static int par_next, par_n, par_left;

static inline uint64_t mix(uint64_t x){ x ^= x>>30; x *= 0xbf58476d1ce4e5b9ULL; x ^= x>>27; x *= 0x94d049bb133111ebULL; x ^= x>>31; return x; }

static Tile *tile_at(Patch *p, int tx, int tz)
{
    if ((p->ntiles + 1) * 2 > p->hcap)
    {
        p->hcap = p->hcap ? p->hcap * 2 : 256;
        free(p->hash);
        p->hash = calloc(p->hcap, sizeof(int));
        for (size_t k = 0; k < p->ntiles; k++)
        {
            size_t i = mix((uint64_t)(uint32_t)p->tiles[k]->tx << 32 | (uint32_t)p->tiles[k]->tz) & (p->hcap - 1);
            while (p->hash[i]) i = (i + 1) & (p->hcap - 1);
            p->hash[i] = (int)k + 1;
        }
    }
    size_t i = mix((uint64_t)(uint32_t)tx << 32 | (uint32_t)tz) & (p->hcap - 1);
    for (; p->hash[i]; i = (i + 1) & (p->hcap - 1))
    {
        Tile *t = p->tiles[p->hash[i] - 1];
        if (t->tx == tx && t->tz == tz) return t;
    }
    if (p->ntiles == p->tcap) p->tiles = realloc(p->tiles, (p->tcap = p->tcap ? p->tcap * 2 : 64) * sizeof(Tile *));
    Tile *t = calloc(1, sizeof(Tile));
    t->tx = tx; t->tz = tz;
    p->tiles[p->ntiles++] = t;
    p->hash[i] = (int)p->ntiles;
    held++;
    return t;
}

static void enqueue(Patch *p, Tile *t)
{
    if (p->qn == p->qcap)
    {
        size_t cap = p->qcap ? p->qcap * 2 : 64;
        Tile **q = malloc(cap * sizeof(Tile *));
        for (size_t i = 0; i < p->qn; i++) q[i] = p->queue[(p->qhead + i) & (p->qcap - 1)];
        free(p->queue);
        p->queue = q; p->qcap = cap; p->qhead = 0;
    }
    t->queued = 1;
    p->queue[(p->qhead + p->qn++) & (p->qcap - 1)] = t;
}

/* the cells of a row that connect to s through m */
static inline uint64_t span(uint64_t s, uint64_t m)
{
    uint64_t a = s & m, b = a, l = m, r = m;
    if (!a) return 0;
    for (int k = 1; k < 64; k *= 2)
    {
        a |= l & (a << k); l &= l << k;
        b |= r & (b >> k); r &= r >> k;
    }
    return a | b;
}

#define BLOCK 8
/* the cells of a row that are in some blocks, and the other way around the blocks that some cells are in */
static inline uint64_t block_row(uint64_t b)
{
    b = (b | b << 28) & 0x0000000f0000000fULL;
    b = (b | b << 14) & 0x0003000300030003ULL;
    b = (b | b << 7) & 0x0101010101010101ULL;
    return b * 0xff;
}
static inline unsigned row_blocks(uint64_t c)
{
    c |= c >> 4; c |= c >> 2; c |= c >> 1;
    return (unsigned)((c & 0x0101010101010101ULL) * 0x0102040810204080ULL >> 56);
}

/* continues the fill through a tile from its sides, or from the cell sx sz in it. Called with the lock, works without it */
static void fill_tile(Patch *p, Tile *t, Scratch *s, int sx, int sz)
{
    uint64_t in[4], from[TILE], f[TILE], open[TILE];
    memcpy(in, t->in, sizeof in);
    memset(t->in, 0, sizeof in);
    t->queued = 0; t->running = 1;
    p->busy++;
    pthread_mutex_unlock(&lock);

    int started = 0;
    if (!t->ready) memset(t->pass, 255, sizeof t->pass);
    for (int j = 0; j < TILE; j++)
    {
        from[j] = (in[WEST] >> j & 1) | (in[EAST] >> j & 1) << 63;
        if (j == 0) from[j] |= in[NORTH];
        if (j == TILE - 1) from[j] |= in[SOUTH];
        if (j == sz) from[j] |= 1ULL << sx;
        f[j] = 0;
    }
    for (;;)
    {   /* fills what is known, then looks at the blocks that were touched and goes on */
        uint64_t want = 0, sure[TILE];
        for (int j = 0; j < TILE; j++)
        {
            sure[j] = block_row(t->known >> (j / BLOCK * (TILE / BLOCK)) & 0xff);
            open[j] = t->pass[j] & ~t->vis[j] & sure[j];
            f[j] = span(f[j] | from[j], open[j]);
        }
        for (int more = 1; more;)
        {
            more = 0;
            for (int j = 1; j < TILE; j++)
                if (f[j - 1] & open[j] & ~f[j]) { f[j] |= span(f[j - 1], open[j]); more = 1; }
            for (int j = TILE - 2; j >= 0; j--)
                if (f[j + 1] & open[j] & ~f[j]) { f[j] |= span(f[j + 1], open[j]); more = 1; }
        }
        if (!~t->known) break;
        for (int j = 0; j < TILE; j++)
        {
            uint64_t c = from[j] | f[j] << 1 | f[j] >> 1 | (j ? f[j - 1] : 0) | (j < TILE - 1 ? f[j + 1] : 0);
            want |= (uint64_t)row_blocks(c & ~sure[j]) << (j / BLOCK * (TILE / BLOCK));
        }
        if (!want) break;
        if (!started) { tile_start(p->w, p->t, s, t->tx, t->tz); started = 1; }
        t->known |= tile_blocks(s, want, t->count, t->pass);
    }

    uint64_t any = 0, out[4] = {f[0], f[TILE - 1], 0, 0};
    int z0 = -1, z1 = -1;
    long long n = 0;
    for (int j = 0; j < TILE; j++)
    {
        if (!f[j]) continue;
        if (z0 < 0) z0 = j;
        z1 = j;
        any |= f[j];
        n += __builtin_popcountll(f[j] & t->count[j]);
        out[WEST] |= (f[j] & 1) << j;
        out[EAST] |= (f[j] >> 63) << j;
        t->vis[j] |= f[j];
    }

    pthread_mutex_lock(&lock);
    t->running = 0; t->ready = 1;
    p->busy--;
    if (any)
    {
        int bx = t->tx * TILE, bz = t->tz * TILE, x0 = bx + __builtin_ctzll(any), x1 = bx + 63 - __builtin_clzll(any);
        if (x0 < p->x0) p->x0 = x0;
        if (x1 > p->x1) p->x1 = x1;
        if (bz + z0 < p->z0) p->z0 = bz + z0;
        if (bz + z1 > p->z1) p->z1 = bz + z1;
    }
    p->count += n;
    if (p->count >= MAX_CELLS) { p->capped = 1; p->qn = 0; }
    if (!p->capped)
    {
        static const int DX[4] = {0, 0, -1, 1}, DZ[4] = {-1, 1, 0, 0};
        int added = 0;
        for (int k = 0; k < 4; k++)
        {
            if (!out[k]) continue;
            Tile *o = tile_at(p, t->tx + DX[k], t->tz + DZ[k]);
            if (o->ready && !o->running)
            {   /* nothing to do if those cells were reached already or don't connect */
                uint64_t left = 0;
                if (k < WEST) left = o->pass[k == NORTH ? TILE - 1 : 0] & ~o->vis[k == NORTH ? TILE - 1 : 0];
                else for (int j = 0; j < TILE; j++) left |= ((o->pass[j] & ~o->vis[j]) >> (k == WEST ? 63 : 0) & 1) << j;
                if (!(out[k] &= left)) continue;
            }
            o->in[k ^ 1] |= out[k];
            if (!o->queued && !o->running) { enqueue(p, o); added++; }
        }
        if ((t->in[0] | t->in[1] | t->in[2] | t->in[3]) && !t->queued) { enqueue(p, t); added++; }
        if (added > 1) pthread_cond_broadcast(&work);
    }
    if (!p->busy && !p->qn)
    {
        p->done = 1;
        pthread_cond_broadcast(&finished);
        pthread_cond_broadcast(&work);
    }
}

/* sets up a measurement and fills its first tile. Called with the lock, works without it */
static void start(Patch *p, Scratch *s)
{
    p->started = 1;
    p->busy++;
    pthread_mutex_unlock(&lock);
    World *w = p->w = malloc(sizeof(World));
    p->t = malloc(sizeof(Target));
    world_init(w, p->seed, p->lb);

    /* determine the biome at the given block then step to the nearest 1:4 cell of it. */
    int x = p->bx >> 2, y = p->by >> 2, z = p->bz >> 2, target = block_biome(w, p->bx, p->by, p->bz);
    if (cell_biome(w, x, y, z) != target)
    {
        int found = 0;
        for (int r = 1; r <= 24 && !found; r++)
        for (int dx = -r; dx <= r && !found; dx++)
        for (int dz = -r; dz <= r && !found; dz++)
        {
            if (abs(dx) != r && abs(dz) != r) continue;
            if (cell_biome(w, x + dx, y, z + dz) == target) { x += dx; z += dz; found = 1; }
        }
        if (!found) target = cell_biome(w, x, y, z);
    }
    p->target = target;
    target_init(p->t, w, target, y);
    p->x0 = p->x1 = x; p->z0 = p->z1 = z;

    pthread_mutex_lock(&lock);
    Tile *t = tile_at(p, x >> TBITS, z >> TBITS);
    p->busy--;
    fill_tile(p, t, s, x & TMASK, z & TMASK);
}

static void *worker(void *arg)
{
    Scratch *s = scratch_new();
    pthread_mutex_lock(&lock);
    for (;;)
    {
        if (par_next < par_n)
        {
            int i = par_next++;
            pthread_mutex_unlock(&lock);
            par_fn(par_arg, i);
            pthread_mutex_lock(&lock);
            if (!--par_left) pthread_cond_broadcast(&finished);
            continue;
        }
        Patch *p = NULL;
        for (size_t i = line_first; i < line_next && !p; i++) if (lines[i % AHEAD]->qn) p = lines[i % AHEAD];
        if (p)
        {
            Tile *t = p->queue[p->qhead];
            p->qhead = (p->qhead + 1) & (p->qcap - 1);
            p->qn--;
            fill_tile(p, t, s, -1, -1);
        }
        else if (line_next < line_end && (held < HELD || line_next == line_first))
        {
            p = lines[line_next++ % AHEAD];
            if (!p->bad) start(p, s);
        }
        else pthread_cond_wait(&work, &lock);
    }
    return arg;
}

static void start_workers(void)
{
    int n = THREADS;
#ifdef _WIN32
    if (n < 1) n = pthread_num_processors_np();
#else
    if (n < 1) n = (int)sysconf(_SC_NPROCESSORS_ONLN);
#endif
    if (n < 1) n = 1;
    for (int i = 0; i < n; i++)
    {
        pthread_t th;
        if (pthread_create(&th, NULL, worker, NULL)) { if (i) break; perror("thread"); exit(1); }
        pthread_detach(th);
    }
}

/* runs fn for every i below n on the workers and waits for it, only from the main thread */
static void parallel(int n, void (*fn)(void *arg, int i), void *arg)
{
    pthread_mutex_lock(&lock);
    par_fn = fn; par_arg = arg; par_next = 0; par_n = par_left = n;
    pthread_cond_broadcast(&work);
    while (par_left) pthread_cond_wait(&finished, &lock);
    par_next = par_n = 0;
    pthread_mutex_unlock(&lock);
}

/* hands a measurement to the workers, there has to be room */
static void submit(Patch *p)
{
    pthread_mutex_lock(&lock);
    if (p->bad) p->done = 1;        /* only holds its place in the output */
    lines[line_end++ % AHEAD] = p;
    pthread_cond_signal(&work);
    pthread_mutex_unlock(&lock);
}

static void free_patch(Patch *p)
{
    pthread_mutex_lock(&lock);
    held -= p->ntiles;
    pthread_cond_broadcast(&work);
    pthread_mutex_unlock(&lock);
    for (size_t i = 0; i < p->ntiles; i++) free(p->tiles[i]);
    free(p->tiles); free(p->hash); free(p->queue); free(p->w); free(p->t); free(p);
}

static inline int floor_div(int a, int b){ return a >= 0 ? a / b : -((-a + b - 1) / b); }

/* pictures have a color number per pixel: the biome, or one of these */
enum { C_BG = 250, C_TEXT, C_DIM, C_RED };

typedef struct { uint8_t *p; int w, h; } Img;

static void fill_rect(Img *im, int x, int y, int w, int h, uint8_t col)
{
    if (x < 0) { w += x; x = 0; }
    if (w > im->w - x) w = im->w - x;
    if (w <= 0) return;
    for (int j = y < 0 ? 0 : y; j < y + h && j < im->h; j++) memset(im->p + (size_t)j * im->w + x, col, w);
}

static int text_width(const char *s, int sc)
{
    int n = (int)strlen(s);
    return n ? (6 * n - 1) * sc : 0;
}

static void draw_text(Img *im, int x, int y, int sc, const char *s, uint8_t col)
{
    for (; *s; s++)
    {
        if (*s < 32 || *s >= 127) continue;
        const uint8_t *gl = FONT[*s - 32];
        for (int r = 0; r < 8; r++)
            for (int c = 0; c < 5; c++)
                if (gl[r] >> c & 1) fill_rect(im, x + c * sc, y + r * sc, sc, sc, col);
        x += 6 * sc;
    }
}

/* the same characters turned for the side label */
static void draw_text_up(Img *im, int x, int y, int sc, const char *s, uint8_t col)
{
    y += text_width(s, sc);
    for (; *s; s++)
    {
        if (*s < 32 || *s >= 127) continue;
        const uint8_t *gl = FONT[*s - 32];
        for (int r = 0; r < 8; r++)
            for (int c = 0; c < 5; c++)
                if (gl[r] >> c & 1) fill_rect(im, x + r * sc, y - (c + 1) * sc, sc, sc, col);
        y -= 6 * sc;
    }
}

/* 31407 -> 31,407 */
static void commas(char *buf, long long v)
{
    char t[32];
    int n = snprintf(t, sizeof t, "%lld", v), k = 0;
    for (int i = 0; i < n; i++)
    {
        if (i && (n - i) % 3 == 0) buf[k++] = ',';
        buf[k++] = t[i];
    }
    buf[k] = 0;
}

/* full biome map, f cells a pixel */
typedef struct { const World *w; Target t; uint8_t *ids; int x0, z0, wide, high, f; } Map;

static void map_row(void *arg, int r)
{
    Map *m = arg;
    Scratch *s = scratch_new();
    uint8_t b[TAREA];
    int h = m->high - r * TILE < TILE ? m->high - r * TILE : TILE;
    for (int x = 0; x < m->wide; x += TILE)
    {
        int n = m->wide - x < TILE ? m->wide - x : TILE;
        tile_biomes(m->w, &m->t, s, (m->x0 + x) * m->f + m->f / 2, (m->z0 + r * TILE) * m->f + m->f / 2, m->f, b);
        for (int j = 0; j < h; j++) memcpy(m->ids + (size_t)(r * TILE + j) * m->wide + x, b + j * TILE, n);
    }
    scratch_free(s);
}

static uint8_t *gen_map(const Patch *p, int x0, int z0, int w, int h, int f)
{
    Map *m = malloc(sizeof(Map));
    uint8_t *ids = malloc((size_t)w * h);
    m->w = p->w; m->ids = ids; m->x0 = x0; m->z0 = z0; m->wide = w; m->high = h; m->f = f;
    target_init(&m->t, p->w, -1, p->by >> 2);
    parallel((h + TILE - 1) / TILE, map_row, m);
    free(m);
    return ids;
}

static void save_png(const char *path, Img im)
{
    uint8_t pal[256][3];
    int light = (BG_COLOR >> 16 & 255) + (BG_COLOR >> 8 & 255) + (BG_COLOR & 255) > 384;
    for (int i = 0; i < 256; i++)
    {
        uint32_t c = i == C_BG ? BG_COLOR : i == C_TEXT ? (light ? 0x303238 : 0xc8ccd4) : i == C_DIM ? 0x7d818a : i == C_RED ? 0xe61e1e : COLORS[i];
        pal[i][0] = c >> 16; pal[i][1] = c >> 8; pal[i][2] = c;
    }
    if (png_write(path, im.p, im.w, im.h, pal, parallel)) perror(path);
}

enum { HORIZONTAL, VERTICAL };

/* the width and height brackets just outside the map, the same on both images so they line up */
typedef struct
{
    int sc, m, gap, tick, lw, th, ww, hw, vl;
    int px0, pz0, px1, pz1, vx, hy, vin, hin, vlx, vly, hlx, hly;
    int minx, minz, maxx, maxz;
    char wl[48], hl[48];
} Marks;

static void place(Marks *k, int w, int h, const char **lines)
{
    int big = w > h ? w : h, sc = (big + 240) / 480;
    if (sc < 1) sc = 1;
    k->sc = sc; k->m = 6 * sc; k->gap = 4 * sc; k->tick = 3 * sc; k->lw = sc / 2 < 1 ? 1 : sc / 2; k->th = 7 * sc;
    k->ww = text_width(k->wl, sc); k->hw = text_width(k->hl, sc);

    /* each label goes in a gap in its bracket, or outside it if it doesn't fit */
    k->vx = -10 * sc - k->lw;
    k->hy = h + 10 * sc + k->th / 2;
    k->vl = SIDE_TEXT == VERTICAL ? k->hw : k->th;
    k->vin = k->vl + 2 * k->gap < k->pz1 - k->pz0;
    k->hin = k->ww + 2 * k->gap < k->px1 - k->px0;
    if (SIDE_TEXT != VERTICAL) k->vlx = k->vx - k->gap - k->hw;
    else k->vlx = k->vin ? k->vx + k->lw / 2 - k->th / 2 : k->vx - k->gap - k->th;
    k->vly = (k->pz0 + k->pz1) / 2 - k->vl / 2;
    k->hlx = (k->px0 + k->px1) / 2 - k->ww / 2;
    k->hly = k->hin ? k->hy - k->th / 2 : k->hy + k->gap;

    k->minx = k->vlx - k->m;
    if (k->hlx - k->m < k->minx) k->minx = k->hlx - k->m;
    k->minz = -(17 * sc + 2 * k->m);
    k->maxx = w + k->m;
    if (k->hlx + k->ww + k->m > k->maxx) k->maxx = k->hlx + k->ww + k->m;

    /* seed and coords top left, sizes top right */
    int left = text_width(lines[0], sc), right = text_width(lines[2], sc);
    if (text_width(lines[1], sc) > left) left = text_width(lines[1], sc);
    if (text_width(lines[3], sc) > right) right = text_width(lines[3], sc);
    if (k->vx + left + 3 * k->m + right > k->maxx) k->maxx = k->vx + left + 3 * k->m + right;
    k->maxz = k->hly + k->th + k->m;
}

static Img annotate(Img src, const Marks *k, const char **lines)
{
    const uint8_t col = C_TEXT, dim = C_DIM;
    Img im = { NULL, k->maxx - k->minx, k->maxz - k->minz };
    im.p = malloc((size_t)im.w * im.h);
    memset(im.p, C_BG, (size_t)im.w * im.h);
    int ox = -k->minx, oz = -k->minz;
    for (int j = 0; j < src.h; j++) memcpy(im.p + (size_t)(j + oz) * im.w + ox, src.p + (size_t)j * src.w, src.w);

    int sc = k->sc, gap = k->gap, lw = k->lw, tick = k->tick, ww = k->ww, vl = k->vl;
    int vx = k->vx + ox, vly = k->vly + oz, hy = k->hy + oz, hlx = k->hlx + ox;
    int vz0 = k->pz0 + oz, vz1 = k->pz1 + 1 + oz, hx0 = k->px0 + ox, hx1 = k->px1 + 1 + ox;
    if (k->vin)
    {
        fill_rect(&im, vx, vz0, lw, vly - gap - vz0, col);
        fill_rect(&im, vx, vly + vl + gap, lw, vz1 - vly - vl - gap, col);
    }
    else fill_rect(&im, vx, vz0, lw, vz1 - vz0, col);
    fill_rect(&im, vx, vz0, tick, lw, col);
    fill_rect(&im, vx, vz1 - lw, tick, lw, col);
    if (k->hin)
    {
        fill_rect(&im, hx0, hy, hlx - gap - hx0, lw, col);
        fill_rect(&im, hlx + ww + gap, hy, hx1 - hlx - ww - gap, lw, col);
    }
    else fill_rect(&im, hx0, hy, hx1 - hx0, lw, col);
    fill_rect(&im, hx0, hy - tick + lw, lw, tick, col);
    fill_rect(&im, hx1 - lw, hy - tick + lw, lw, tick, col);
    if (SIDE_TEXT == VERTICAL) draw_text_up(&im, k->vlx + ox, vly, sc, k->hl, col);
    else draw_text(&im, k->vlx + ox, vly, sc, k->hl, col);
    draw_text(&im, hlx, k->hly + oz, sc, k->wl, col);
    draw_text(&im, vx, k->m, sc, lines[0], col);
    draw_text(&im, vx, k->m + 10 * sc, sc, lines[1], dim);
    for (int i = 2; i < 4; i++) draw_text(&im, im.w - k->m - text_width(lines[i], sc), k->m + 10 * sc * (i - 2), sc, lines[i], col);
    return im;
}

/* the normal biome map and the biome on its own, on the same canvas so they line up */
static void write_images(const Patch *p, const char *base, const char **lines, int f)
{
    int x0 = p->x0, z0 = p->z0, x1 = p->x1, z1 = p->z1;
    Marks k;
    char num[32];
    commas(num, (long long)(x1 - x0 + 1) * 4); snprintf(k.wl, sizeof k.wl, "%s blocks", num);
    commas(num, (long long)(z1 - z0 + 1) * 4); snprintf(k.hl, sizeof k.hl, "%s blocks", num);
    int mx0 = floor_div(x0 - IMG_PAD, f), mz0 = floor_div(z0 - IMG_PAD, f);
    k.px0 = floor_div(x0, f) - mx0; k.pz0 = floor_div(z0, f) - mz0;
    k.px1 = floor_div(x1, f) - mx0; k.pz1 = floor_div(z1, f) - mz0;
    int w = floor_div(x1 + IMG_PAD, f) - mx0 + 1, h = floor_div(z1 + IMG_PAD, f) - mz0 + 1;
    size_t n = (size_t)w * h;
    char path[300];

    /* pixels with at least one counted or bridged cell in them */
    uint8_t *in = calloc(n, 1);
    for (size_t t = 0; t < p->ntiles; t++)
    {
        const Tile *a = p->tiles[t];
        const int px = a->tx * (TILE / f) - mx0, pz = a->tz * (TILE / f) - mz0;    /* the tile's first pixel, f divides TILE */
        for (int j = 0; j < TILE; j += f)
        {
            uint64_t v = 0, one = f == 1 ? ~0ULL : f == 4 ? 0x1111111111111111ULL : 0x0001000100010001ULL;
            for (int k = 0; k < f; k++) v |= a->vis[j + k];
            for (int k = 1; k < f; k *= 2) v |= v >> k;     /* the lowest bit of a pixel gets those of all its cells */
            for (v &= one; v; v &= v - 1) in[(size_t)(pz + j / f) * w + px + __builtin_ctzll(v) / f] = 1;
        }
    }

    uint8_t *map = gen_map(p, mx0, mz0, w, h, f), *only = malloc(n), show[256] = {0};
    show[p->target] = 1;
    for (int i = 0; i < 4 && p->t->p->bridge; i++) show[p->t->p->cross[i]] = 1;
    for (size_t i = 0; i < n; i++) only[i] = in[i] && show[map[i]] ? map[i] : C_BG;

    Img ms = { map, w, h }, os = { only, w, h };
    place(&k, w, h, lines);
    Img im = annotate(ms, &k, lines);
    snprintf(path, sizeof path, IMG_DIR "/%s_map.png", base);
    save_png(path, im);
    free(im.p);
    im = annotate(os, &k, lines);
    snprintf(path, sizeof path, IMG_DIR "/%s_only.png", base);
    save_png(path, im);
    free(im.p); free(in); free(map); free(only);

    printf("Images: " IMG_DIR "/%s_only.png, " IMG_DIR "/%s_map.png (1:%d, %dx%d)\n", base, base, 4 * f, im.w, im.h);
}

/* the biome map centered on the coords with a ring (radius r) or box (side r) over it, both in blocks */
static void write_ring(const Patch *p, const char *base, int box, int r)
{
    int bx = p->bx, bz = p->bz, img = p->img;
    int rc = (box ? r / 2 : r) / 4 + 1, cx = floor_div(bx, 4), cz = floor_div(bz, 4);
    int f = img == 16 ? 4 : 1;
    if (img != 4) while ((2 * (rc + IMG_PAD)) / f > IMG_MAX && f < 16) f *= 4;
    int x0 = floor_div(cx - rc - IMG_PAD, f), z0 = floor_div(cz - rc - IMG_PAD, f);
    int x1 = floor_div(cx + rc + IMG_PAD, f), z1 = floor_div(cz + rc + IMG_PAD, f);
    int w = x1 - x0 + 1, h = z1 - z0 + 1;
    uint8_t *pix = gen_map(p, x0, z0, w, h, f);

    double bpp = 4.0 * f, half = (w > 2500 ? 3 : w > 800 ? 2 : 1) * bpp / 2;
    for (int j = 0; j < h; j++)
    for (int i = 0; i < w; i++)
    {
        double dx = (x0 + i + 0.5) * bpp - bx, dz = (z0 + j + 0.5) * bpp - bz;
        double d = box ? (fabs(dx) > fabs(dz) ? fabs(dx) : fabs(dz)) : sqrt(dx * dx + dz * dz);
        if (fabs(d - (box ? r / 2.0 : r)) <= half) pix[(size_t)j * w + i] = C_RED;
    }

    char path[300];
    snprintf(path, sizeof path, IMG_DIR "/%s_%s%d.png", base, box ? "box" : "ring", r);
    save_png(path, (Img){ pix, w, h });
    free(pix);
    printf("Image: %s (1:%d, %dx%d)\n", path, 4 * f, w, h);
}

static int is_num(const char *s)
{
    char *e;
    strtoll(s, &e, 10);
    return *s && !*e;
}

static void usage(const char *exe)
{
    fprintf(stderr, "usage: %s <seed> [x z] [LB] [y] [img|img4|img16] [ring <radius>|box <side>]\n", exe);
    fprintf(stderr, "       %s list <file>\n", exe);
}

/* a measurement from the arguments after the exe name */
static Patch *parse(int argc, char **argv)
{
    Patch *p = calloc(1, sizeof(Patch));
    p->by = 256; p->bad = 1;
    if (argc < 1 || !is_num(argv[0])) return p;
    snprintf(p->name, sizeof p->name, "%s", argv[0]);
    p->seed = (uint64_t)strtoll(argv[0], NULL, 10);
    int i = 1;
    if (argc >= 3 && is_num(argv[1]) && is_num(argv[2])) { p->bx = atoi(argv[1]); p->bz = atoi(argv[2]); i = 3; }
    for (; i < argc; i++)
    {
        int arg = i + 1 < argc && is_num(argv[i + 1]) ? atoi(argv[i + 1]) : 0;
        if (!strcmp(argv[i], "LB") || !strcmp(argv[i], "lb")) p->lb = 1;
        else if (!strcmp(argv[i], "img")) p->img = 1;
        else if (!strcmp(argv[i], "img4")) p->img = 4;
        else if (!strcmp(argv[i], "img16")) p->img = 16;
        else if (!strcmp(argv[i], "ring") && arg > 0) { p->ring = arg; i++; }
        else if (!strcmp(argv[i], "box") && arg > 0) { p->box = arg; i++; }
        else if (is_num(argv[i])) { p->by = atoi(argv[i]); p->yset = 1; }
        else return p;
    }
    p->bad = 0;
    return p;
}

/* waits for the oldest measurement and writes its result and images, returns 0 if it worked */
static int finish(const char *exe)
{
    pthread_mutex_lock(&lock);
    Patch *p = lines[line_first % AHEAD];
    while (!p->done) pthread_cond_wait(&finished, &lock);
    if (++line_first > line_next) line_next = line_first;
    pthread_mutex_unlock(&lock);

    if (p->bad) { usage(exe); free_patch(p); return 1; }
    long long seed = (long long)p->seed, count = p->count;
    if (p->capped)
    {
        fprintf(stderr, "%lld %d %d: patch exceeds %lld cells at this point; check the coordinates and Y depth\n",
            seed, p->bx, p->bz, (long long)MAX_CELLS);
        free_patch(p);
        return 1;
    }

    const char *lb = p->lb ? " LB" : "";
    char nm[64], ys[48] = "";
    if (BIOME_NAMES[p->target]) snprintf(nm, sizeof nm, "%s%s", BIOME_NAMES[p->target], lb);
    else snprintf(nm, sizeof nm, "id %d%s", p->target, lb);
    if (p->yset) snprintf(ys, sizeof ys, "Y=%d | ", p->by);
    printf("Biome: %s | %s1:4 Size: %lld | Blocks^2 Size: %lld\n", nm, ys, count, count * 16);
    FILE *out = fopen(RESULTS_FILE, "a");
    if (out)
    {
        fprintf(out, "Seed: %lld | Coords: %d %d | Biome: %s | %s1:4 Size: %lld | Blocks^2 Size: %lld\n",
            seed, p->bx, p->bz, nm, ys, count, count * 16);
        fclose(out);
    }

    if (p->img || p->ring || p->box)
    {
        make_dir(IMG_DIR);
        char base[160], nb[64];
        snprintf(nb, sizeof nb, "%s", nm);
        for (char *c = nb; *c; c++) if (*c == ' ') *c = '_';
        int n = snprintf(base, sizeof base, "%lld_%s", seed, nb);
        if (p->yset) snprintf(base + n, sizeof base - n, "_y%d", p->by);
        if (p->img)
        {
            int f = p->img == 16 ? 4 : 1, span = p->x1 - p->x0 > p->z1 - p->z0 ? p->x1 - p->x0 : p->z1 - p->z0;
            if (p->img == 1) while ((span + 2 * IMG_PAD) / f > IMG_MAX && f < 16) f *= 4;
            char l1[32], l2[64], l3[64], l4[64], num[32];
            snprintf(l1, sizeof l1, "%lld", seed);
            n = snprintf(l2, sizeof l2, "%d %d%s", p->bx, p->bz, p->lb ? " [LB]" : "");
            if (p->yset) snprintf(l2 + n, sizeof l2 - n, " [Y=%d]", p->by);
            commas(num, count); snprintf(l3, sizeof l3, "1:4 Size: %s", num);
            commas(num, count * 16); snprintf(l4, sizeof l4, "Blocks^2 Size: %s", num);
            const char *lines[4] = { l1, l2, l3, l4 };
            write_images(p, base, lines, f);
        }
        if (p->ring) write_ring(p, base, 0, p->ring);
        if (p->box) write_ring(p, base, 1, p->box);
    }
    free_patch(p);
    return 0;
}

int main(int argc, char *argv[])
{
    if (argc < 2 || (!strcmp(argv[1], "list") && argc < 3)) { usage(argv[0]); return 1; }
    FILE *in = NULL;
    if (!strcmp(argv[1], "list") && !(in = fopen(argv[2], "r"))) { perror(argv[2]); return 1; }
    start_workers();
    if (!in)
    {
        submit(parse(argc - 1, argv + 1));
        return finish(argv[0]);
    }

    char line[512];
    int done = 0, failed = 0, more = 1;
    while (more || line_first < line_end)
    {
        while (more && line_end - line_first < AHEAD)
        {
            if (!fgets(line, sizeof line, in)) { more = 0; break; }
            char *tok[16];
            int nt = 0;
            for (char *t = strtok(line, " \t\r\n"); t && nt < 16; t = strtok(NULL, " \t\r\n")) tok[nt++] = t;
            if (nt && is_num(tok[0])) submit(parse(nt, tok));
        }
        if (line_first == line_end) break;
        printf("%s: ", lines[line_first % AHEAD]->name);
        fflush(stdout);
        if (finish(argv[0])) failed++;
        else done++;
    }
    fclose(in);
    if (failed) printf("Done: %d measured, %d failed\n", done, failed);
    else printf("Done: %d measured\n", done);
    return 0;
}
