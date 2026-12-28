/* png.h: writes a picture with a palette as a PNG, in parallel */
#ifndef PNG_H
#define PNG_H

#include <stdint.h>

/* calls fn(arg, i) for every i below n, in any order and from any thread, and returns when all are done */
typedef void (*Parallel)(int n, void (*fn)(void *arg, int i), void *arg);

/* pix has a palette index per pixel, returns 0 if it worked */
int png_write(const char *path, const uint8_t *pix, int w, int h, const uint8_t palette[256][3], Parallel parallel);

#endif
