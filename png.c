/* png.c: a PNG writer for biome maps. The rows are compressed in strips that don't wait for each other. Maps are runs of
   the same color that continue from row to row, so the only matches tried are the last pixel and the row above. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "png.h"

#define STRIP 64
#define ADLER 65521u

typedef struct { uint8_t *p; size_t n, cap; uint64_t acc; int nb; } Bits;

static void put_bits(Bits *b, uint32_t v, int n)
{
    b->acc |= (uint64_t)v << b->nb;
    b->nb += n;
    if (b->n + 16 > b->cap) b->p = realloc(b->p, b->cap = b->cap * 2 + 64);
    while (b->nb >= 8) { b->p[b->n++] = (uint8_t)b->acc; b->acc >>= 8; b->nb -= 8; }
}

static void align_bits(Bits *b) { if (b->nb) put_bits(b, 0, 8 - b->nb); }

static void put_be(uint8_t *p, uint32_t v) { p[0] = v >> 24; p[1] = v >> 16; p[2] = v >> 8; p[3] = v; }

static uint32_t CRC[256];

static void init_crc(void)
{
    for (uint32_t i = 0; i < 256; i++)
    {
        uint32_t c = i;
        for (int k = 0; k < 8; k++) c = c & 1 ? 0xedb88320u ^ (c >> 1) : c >> 1;
        CRC[i] = c;
    }
}

static uint32_t crc(uint32_t c, const uint8_t *p, size_t n)
{
    while (n--) c = CRC[(c ^ *p++) & 255] ^ (c >> 8);
    return c;
}

static int write_chunk(FILE *f, const char *type, const uint8_t *p, size_t n)
{
    uint8_t a[8], e[4];
    put_be(a, (uint32_t)n);
    memcpy(a + 4, type, 4);
    put_be(e, ~crc(crc(~0u, a + 4, 4), p, n));
    return fwrite(a, 1, 8, f) != 8 || fwrite(p, 1, n, f) != n || fwrite(e, 1, 4, f) != 4;
}

/* Huffman code lengths of at most max bits. Flattens the counts until they fit */
static void code_lengths(const uint32_t *freq, int n, int max, uint8_t *len)
{
    uint32_t f[288];
    int used = 0;
    for (int i = 0; i < n; i++) { f[i] = freq[i]; used += f[i] != 0; }
    for (int i = 0; used < 2 && i < n; i++) if (!f[i]) { f[i] = 1; used++; }    /* some readers want two codes */
    for (;;)
    {
        uint64_t w[576];
        int up[576], live[288], m = 0, next = n, deep = 0;
        for (int i = 0; i < n; i++) if (f[i]) { w[i] = f[i]; live[m++] = i; }
        while (m > 1)
        {
            for (int k = 0; k < 2; k++)     /* the two smallest to the end */
                for (int i = 0; i < m - 1 - k; i++)
                    if (w[live[i]] < w[live[m - 1 - k]]) { int t = live[i]; live[i] = live[m - 1 - k]; live[m - 1 - k] = t; }
            w[next] = w[live[m - 1]] + w[live[m - 2]];
            up[live[m - 1]] = up[live[m - 2]] = next;
            live[m - 2] = next++;
            m--;
        }
        for (int i = 0; i < n; i++)
        {
            len[i] = 0;
            if (!f[i]) continue;
            for (int k = i; k != next - 1; k = up[k]) len[i]++;
            if (len[i] > deep) deep = len[i];
        }
        if (deep <= max) return;
        for (int i = 0; i < n; i++) if (f[i]) f[i] = f[i] / 2 + 1;
    }
}

static void make_codes(const uint8_t *len, int n, uint16_t *code)
{
    int c = 0;
    for (int l = 1; l <= 15; l++, c <<= 1)
        for (int i = 0; i < n; i++)
        {
            if (len[i] != l) continue;
            code[i] = 0;
            for (int k = 0; k < l; k++) code[i] |= (c >> k & 1) << (l - 1 - k);
            c++;
        }
}

static const uint16_t LEN_BASE[29] = {3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258};
static const uint8_t LEN_EXTRA[29] = {0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0};
static const uint16_t DIST_BASE[30] = {1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577};

typedef struct { uint16_t len, dist; } Token;       /* dist 0: len is a pixel */

static int len_code(int l) { int c = 28; while (LEN_BASE[c] > l) c--; return c; }
static int dist_code(int d) { int c = 29; while (DIST_BASE[c] > d) c--; return c; }

static void deflate(Bits *b, const Token *tok, size_t n, int last)
{
    static const uint8_t ORDER[19] = {16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15};
    uint32_t fl[286] = {0}, fd[30] = {0}, fc[19] = {0};
    uint8_t len[316], *ll = len, ld[30], lc[19], lcode[259], dcode[4] = {0};
    uint16_t cl[286] = {0}, cd[30] = {0}, cc[19] = {0}, dval[4] = {0};
    for (int l = 3; l <= 258; l++) lcode[l] = len_code(l);
    for (size_t i = 0; i < n; i++)
    {
        if (!tok[i].dist) { fl[tok[i].len]++; continue; }
        fl[257 + lcode[tok[i].len]]++;
        int k = 0;
        while (dval[k] && dval[k] != tok[i].dist) k++;      /* there are only four distances */
        if (!dval[k]) { dval[k] = tok[i].dist; dcode[k] = dist_code(tok[i].dist); }
        fd[dcode[k]]++;
    }
    fl[256] = 1;
    code_lengths(fl, 286, 15, ll);
    code_lengths(fd, 30, 15, ld);
    make_codes(ll, 286, cl);
    make_codes(ld, 30, cd);
    memcpy(len + 286, ld, 30);
    for (int i = 0; i < 316; i++) fc[len[i]]++;
    code_lengths(fc, 19, 7, lc);
    make_codes(lc, 19, cc);

    put_bits(b, last | 2 << 1, 3);
    put_bits(b, 286 - 257, 5); put_bits(b, 30 - 1, 5); put_bits(b, 19 - 4, 4);
    for (int i = 0; i < 19; i++) put_bits(b, lc[ORDER[i]], 3);
    for (int i = 0; i < 316; i++) put_bits(b, cc[len[i]], lc[len[i]]);
    for (size_t i = 0; i < n; i++)
    {
        int l = tok[i].len, d = tok[i].dist;
        if (!d) { put_bits(b, cl[l], ll[l]); continue; }
        int c = lcode[l], k = 0;
        put_bits(b, cl[257 + c], ll[257 + c]);
        put_bits(b, l - LEN_BASE[c], LEN_EXTRA[c]);
        while (dval[k] != d) k++;
        c = dcode[k];
        put_bits(b, cd[c], ld[c]);
        put_bits(b, d - DIST_BASE[c], c < 4 ? 0 : c / 2 - 1);
    }
    put_bits(b, cl[256], ll[256]);
    if (!last)
    {   /* an empty block, so the strip ends on a whole byte */
        put_bits(b, 0, 3);
        align_bits(b);
        put_bits(b, 0xffff0000u, 32);
    }
    align_bits(b);
}

typedef struct { const uint8_t *pix; int w, h, strips; Bits *out; uint32_t *adler; } Job;

static int match(const uint8_t *p, const uint8_t *q, int max)
{
    int n = 0;
    while (n + 8 <= max && !memcmp(p + n, q + n, 8)) n += 8;
    while (n < max && p[n] == q[n]) n++;
    return n;
}

static void strip(void *arg, int s)
{
    Job *j = arg;
    int r0 = s * STRIP, r1 = r0 + STRIP < j->h ? r0 + STRIP : j->h, from = r0 < 2 ? 0 : r0 - 2;
    size_t row = (size_t)j->w + 1, size = (r1 - from) * row, nt = 0;
    uint8_t *raw = malloc(size);
    for (int r = from; r < r1; r++)
    {
        raw[(r - from) * row] = 0;
        memcpy(raw + (r - from) * row + 1, j->pix + (size_t)r * j->w, j->w);
    }
    Token *tok = malloc(((r1 - r0) * row + 1) * sizeof(Token));
    size_t dist[4] = {1, row, row - 1, row + 1};
    uint32_t a = 1, b = 0;
    for (size_t p = (r0 - from) * row, k = 0; p < size; p++)
    {
        a += raw[p]; b += a;
        if (++k == 5552) { a %= ADLER; b %= ADLER; k = 0; }
    }
    j->adler[s] = b % ADLER << 16 | a % ADLER;
    for (size_t p = (r0 - from) * row; p < size;)
    {
        int max = size - p < 258 ? (int)(size - p) : 258, best = 2, at = 0;
        for (int k = 0; k < 4 && best < max; k++)
        {
            if (dist[k] > p || dist[k] > 32768 || (k > 1 && dist[k] < 2)) continue;
            int n = match(raw + p, raw + p - dist[k], max);
            if (n > best) { best = n; at = (int)dist[k]; }
        }
        if (at) { tok[nt++] = (Token){best, at}; p += best; }
        else tok[nt++] = (Token){raw[p++], 0};
    }
    if (!s) { put_bits(&j->out[s], 0x0178, 16); }
    deflate(&j->out[s], tok, nt, s == j->strips - 1);
    free(raw); free(tok);
}

int png_write(const char *path, const uint8_t *pix, int w, int h, const uint8_t palette[256][3], Parallel parallel)
{
    FILE *f = fopen(path, "wb");
    if (!f) return 1;
    init_crc();
    Job j = { pix, w, h, (h + STRIP - 1) / STRIP, NULL, NULL };
    j.out = calloc(j.strips, sizeof(Bits));
    j.adler = malloc(j.strips * sizeof(uint32_t));
    parallel(j.strips, strip, &j);

    uint32_t a = 1, b = 0;
    for (int s = 0; s < j.strips; s++)
    {   /* joins the checksums of the strips */
        uint64_t n = ((uint64_t)w + 1) * (s < j.strips - 1 ? STRIP : h - s * STRIP);
        uint32_t c = j.adler[s] & 0xffff, d = j.adler[s] >> 16;
        b = (uint32_t)((b + d + (n % ADLER) * (a + ADLER - 1)) % ADLER);
        a = (a + c + ADLER - 1) % ADLER;
    }
    Bits *last = &j.out[j.strips - 1];
    uint8_t head[13];
    put_be(head, b << 16 | a);
    for (int i = 0; i < 4; i++) put_bits(last, head[i], 8);

    put_be(head, w); put_be(head + 4, h);
    head[8] = 8; head[9] = 3; head[10] = head[11] = head[12] = 0;
    int bad = fwrite("\x89PNG\r\n\x1a\n", 1, 8, f) != 8;
    bad |= write_chunk(f, "IHDR", head, 13);
    bad |= write_chunk(f, "PLTE", palette[0], 768);
    for (int s = 0; s < j.strips; s++)
    {
        bad |= write_chunk(f, "IDAT", j.out[s].p, j.out[s].n);
        free(j.out[s].p);
    }
    bad |= write_chunk(f, "IEND", head, 0);
    bad |= fclose(f);
    free(j.out); free(j.adler);
    return bad;
}
