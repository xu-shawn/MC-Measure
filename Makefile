CC      = gcc
# -ffp-contract=off keeps the results the same on every PC, only tile.c doesn't need it
CFLAGS  = -O3 -ffp-contract=off -fwrapv -Wall -Ilib
LDFLAGS = -lm -lpthread

CORE_SRCS = lib/generator.c lib/layers.c lib/biomenoise.c lib/biomes.c lib/noise.c lib/terrainnoise.c
CORE_OBJS = $(CORE_SRCS:.c=.o)
OBJS      = $(CORE_OBJS) fast.o png.o tile.o
HEADERS   = $(wildcard *.h lib/*.h lib/tables/*.h)

# tile.c is also compiled for processors with AVX2, the program picks one when it runs
ifneq ($(filter x86_64% i%86% amd64% mingw%,$(shell $(CC) -dumpmachine)),)
OBJS     += tile_avx2.o
endif

# gcc on Windows doesn't align the stack for 32 byte vectors, so there tile.c only uses them if the assembler can do without
ifeq ($(OS),Windows_NT)
UNALIGNED = -Wa,-muse-unaligned-vector-move
ifneq ($(shell $(CC) $(UNALIGNED) -c png.c -o probe.o && echo yes),yes)
UNALIGNED = -mprefer-vector-width=128
else
UNALIGNED += -DUNALIGNED_MOVES
endif
endif

all: measure

measure: measure.c $(OBJS) $(HEADERS)
	$(CC) $(CFLAGS) measure.c $(OBJS) -o measure $(LDFLAGS)

tile.o: tile.c $(HEADERS)
	$(CC) $(CFLAGS) -ffp-contract=fast -c $< -o $@

tile_avx2.o: tile.c $(HEADERS)
	$(CC) $(CFLAGS) -ffp-contract=fast -mavx2 -mfma -mpopcnt -mbmi $(UNALIGNED) -DKERNEL=KERNEL_AVX2 -c $< -o $@

%.o: %.c $(HEADERS)
	$(CC) $(CFLAGS) -c $< -o $@

# compares the fast way of finding biomes with cubiomes, cell by cell
check: check.c fast.c tile.c $(OBJS) $(HEADERS)
	$(CC) $(CFLAGS) check.c $(filter-out fast.o tile.o,$(OBJS)) -o check $(LDFLAGS)
	./check

clean:
	rm -f measure measure.exe check check.exe probe.o $(OBJS)

.PHONY: all clean check
