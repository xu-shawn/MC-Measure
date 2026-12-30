# The proofs that MC-Measure counts the right cells. This needs elan (https://github.com/leanprover/elan), which gets the
# version of Lean in lean-toolchain, and nothing else.

CORE = generator layers biomenoise biomes noise terrainnoise

# checks all proofs, and that they are about the numbers in the C sources
all: same
	lake build

export: export.c $(wildcard ../*.c ../*.h ../lib/*.h ../lib/*.c ../lib/tables/*.h)
	$(CC) -O1 -ffp-contract=off -fwrapv -w -I../lib export.c $(CORE:%=../lib/%.c) -o export -lm -lpthread

tables: export
	./export > MeasureProof/Tables.lean

same: export
	./export | cmp - MeasureProof/Tables.lean

clean:
	rm -rf export .lake

.PHONY: all tables same clean
