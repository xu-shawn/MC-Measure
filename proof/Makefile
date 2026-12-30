# The proofs that MC-Measure counts the right cells. This needs elan (https://github.com/leanprover/elan), which gets the
# version of Lean in lean-toolchain, and nothing else.

# How many files Lean works on at the same time, about. One needs up to 1.5 GB of memory (see lakefile.toml), and two are enough to keep the build short
export LEAN_NUM_THREADS ?= 2

CORE = generator layers biomenoise biomes noise terrainnoise

# checks all proofs, that they are about the numbers in the C sources, and that the model does the same as the C code
all: same
	lake build
	$(MAKE) replay

export: export.c $(wildcard ../*.c ../*.h ../lib/*.h ../lib/*.c ../lib/tables/*.h)
	$(CC) -O1 -ffp-contract=off -fwrapv -w -I../lib export.c $(CORE:%=../lib/%.c) -o export -lm -lpthread

tables: export
	./export > MeasureProof/Tables.lean
	./export terrain > MeasureProof/Land.lean

same: export
	./export | cmp - MeasureProof/Tables.lean
	./export terrain | cmp - MeasureProof/Land.lean

# tile.c with the calls that trace.c looks at
traced.c: ../tile.c
	awk '/^static void cell_states/ { print "static vi seen_settle(int at, Scratch *s, int i, vf x, vf err);\nstatic int seen_dig(Scratch *s, int i, Span *x);"; inside = 1 } \
	inside { while (sub(/settle\(s, i, /, "seen_settle(" n + 1 ", s, i, ")) n++ } /^}/ { inside = 0 } \
	sub(/if \(dig\(s, i, x\)\)/, "if (seen_dig(s, i, x))") { m++ } { print } END { exit n != 5 || m != 1 }' $< > $@ || (rm $@; false)

trace4 trace8: trace.c traced.c $(wildcard ../*.c ../*.h ../lib/*.h ../lib/*.c ../lib/tables/*.h)
	$(CC) -O2 -ffp-contract=off -fwrapv -w -I.. -I../lib $(if $(filter trace8,$@),-mavx2 -mfma -mpopcnt -mbmi) trace.c $(CORE:%=../lib/%.c) -o $@ -lm -lpthread

tracefill: tracefill.c $(wildcard ../*.c ../*.h ../lib/*.h ../lib/*.c ../lib/tables/*.h)
	$(CC) -O2 -ffp-contract=off -fwrapv -w -I../lib tracefill.c ../fast.c ../png.c $(CORE:%=../lib/%.c) -o $@ -lm -lpthread

# the C code and the model with the same numbers
replay: tracefill trace4 $(if $(shell grep -m 1 avx2 /proc/cpuinfo 2>/dev/null),trace8)
	lake build replay
	for t in $^; do ./$$t | .lake/build/bin/replay || exit 1; done

clean:
	rm -rf export traced.c trace4 trace8 tracefill .lake

.PHONY: all tables same replay clean
