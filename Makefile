CC      = gcc
# -ffp-contract=off keeps the results the same on every PC, only fast.c doesn't need it
CFLAGS  = -O3 -march=native -ffp-contract=off -fwrapv -Wall -Ilib
LDFLAGS = -lm -lpthread

CORE_SRCS = lib/generator.c lib/layers.c lib/biomenoise.c lib/biomes.c lib/noise.c lib/terrainnoise.c
CORE_OBJS = $(CORE_SRCS:.c=.o)
OBJS      = $(CORE_OBJS) fast.o png.o
HEADERS   = $(wildcard *.h lib/*.h lib/tables/*.h)

# gcc on Windows doesn't align the stack for AVX, so fast.c only uses it if the assembler can do without
ifeq ($(OS),Windows_NT)
UNALIGNED = -Wa,-muse-unaligned-vector-move
ifneq ($(shell $(CC) $(UNALIGNED) -c png.c -o probe.o && echo yes),yes)
UNALIGNED =
else
UNALIGNED += -DUNALIGNED_MOVES
endif
endif

all: measure

measure: measure.c $(OBJS) $(HEADERS)
	$(CC) $(CFLAGS) measure.c $(OBJS) -o measure $(LDFLAGS)

fast.o: fast.c $(HEADERS)
	$(CC) $(CFLAGS) -ffp-contract=fast $(UNALIGNED) -c $< -o $@

%.o: %.c $(HEADERS)
	$(CC) $(CFLAGS) -c $< -o $@

# compares the fast way of finding biomes with cubiomes, cell by cell
check: check.c $(OBJS) $(HEADERS)
	$(CC) $(CFLAGS) check.c $(OBJS) -o check $(LDFLAGS)
	./check

clean:
	rm -f measure measure.exe check check.exe probe.o $(OBJS)

.PHONY: all clean check
