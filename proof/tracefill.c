/* Records for Replay.lean what the flood fill in measure.c does on made-up maps, tile by tile, with one worker */
#include "../tile.h"
const Kernel KERNEL_ANY, KERNEL_AVX2;       /* not used here */
#define tile_start made_up_start
#define tile_blocks made_up_blocks
#define main measure_main
static void made_up_start(const World *w, const Target *t, Scratch *s, int tx, int tz);
static uint64_t made_up_blocks(Scratch *s, uint64_t blocks, uint64_t count[TILE], uint64_t pass[TILE]);
#include "../measure.c"
#undef main

#define R 3             /* the tiles from -R to R have cells that connect */
#define SIDE (2 * R + 1)
static uint64_t state = 1;
static uint64_t rnd(void) { state ^= state << 13; state ^= state >> 7; state ^= state << 17; return state * 0x2545f4914f6cdd1dULL; }

typedef struct { uint64_t slow, pass[TILE], count[TILE]; } Made;
static Made made[SIDE][SIDE];
static const Made *now;
static uint64_t begun;

static void made_up_start(const World *w, const Target *t, Scratch *s, int tx, int tz)
{
    static const Made EMPTY;
    now = abs(tx) <= R && abs(tz) <= R ? &made[tz + R][tx + R] : &EMPTY;
    begun = 0;
}

/* gives all blocks of a quarter of the tile when one of them is asked for, but the slow ones only when they are, like tile.c */
static uint64_t made_up_blocks(Scratch *s, uint64_t blocks, uint64_t count[TILE], uint64_t pass[TILE])
{
    uint64_t new = 0;
    for (int q = 0; q < 4; q++)
    {
        uint64_t m = 0x0f0f0f0fULL << (q & 1) * 4 << (q >> 1) * 32;
        if (blocks & m && !(begun & m)) new |= m;
    }
    begun |= new;
    new = (new & ~now->slow) | (blocks & now->slow & begun);
    for (int j = 0; j < TILE; j++)
    {
        uint64_t in = 0;
        for (int b = 0; b < 8; b++) if (new >> (j / 8 * 8 + b) & 1) in |= 0xffULL << 8 * b;
        count[j] = (count[j] & ~in) | (now->count[j] & in);
        pass[j] = (pass[j] & ~in) | (now->pass[j] & in);
    }
    return new;
}

static uint64_t sum(const uint64_t x[TILE])
{
    uint64_t h = 0;
    for (int j = 0; j < TILE; j++) h = (h ^ x[j]) * 0x9e3779b97f4a7c15ULL + (h >> 32);
    return h;
}

static void step(Patch *p, Tile *t, int sx, int sz)
{
    fill_tile(p, t, NULL, sx, sz);
    printf(" %d %d %lld %zu %llx %llx %llx %llx", t->tx, t->tz, p->count, p->qn, (unsigned long long)t->known,
        (unsigned long long)sum(t->vis), (unsigned long long)sum(t->count), (unsigned long long)sum(t->pass));
    for (int k = 0; k < 4; k++) printf(" %llx", (unsigned long long)t->in[k]);
}

int main(int argc, char **argv)
{
    const int maps = argc > 1 ? atoi(argv[1]) : 40;
    for (int n = 0; n < maps; n++)
    {
        /* cells that are together in squares of some size, some full and some empty, near the share where a patch gets big */
        const int size = 1 + (int)(rnd() % 9), most = SIDE * TILE, share = 50 + (int)(rnd() % 25), bridges = (int)(rnd() % 40);
        const uint64_t key = rnd();
        int x, z, ok = 0;
        for (int j = 0; j < most; j++)
            for (int i = 0; i < most; i++)
            {
                Made *m = &made[j / TILE][i / TILE];
                uint64_t bit = 1ULL << i % TILE, h = mix(key ^ mix((uint64_t)(i / size) << 32 | (j / size)));
                if (!(i % TILE) && !(j % TILE)) m->slow = rnd() & rnd();
                if (!(i % TILE)) m->pass[j % TILE] = m->count[j % TILE] = 0;
                if (h % 100 < share) { m->pass[j % TILE] |= bit; if (h / 100 % 100 >= bridges) m->count[j % TILE] |= bit; }
            }
        do
        {
            x = (int)(rnd() % most) - R * TILE; z = (int)(rnd() % most) - R * TILE;
            ok = made[(z >> TBITS) + R][(x >> TBITS) + R].pass[z & TMASK] >> (x & TMASK) & 1;
        } while (!ok);
        printf("fill %d %d %d", x, z, R);
        for (int a = 0; a < SIDE; a++) for (int b = 0; b < SIDE; b++)
        {
            printf(" %llx", (unsigned long long)made[a][b].slow);
            for (int j = 0; j < TILE; j++) printf(" %llx %llx", (unsigned long long)made[a][b].pass[j], (unsigned long long)made[a][b].count[j]);
        }
        /* what start and worker do */
        Patch *p = calloc(1, sizeof *p);
        pthread_mutex_lock(&lock);
        step(p, tile_at(p, x >> TBITS, z >> TBITS), x & TMASK, z & TMASK);
        while (p->qn)
        {
            Tile *t = p->queue[p->qhead];
            p->qhead = (p->qhead + 1) & (p->qcap - 1);
            p->qn--;
            step(p, t, -1, -1);
        }
        pthread_mutex_unlock(&lock);
        printf(" %d\n", p->done);
        free_patch(p);
    }
    return 0;
}
