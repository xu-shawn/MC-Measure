import MeasureProof.OnProcessor
import MeasureProof.Reach

/-! # MC-Measure counts the right cells

`measure_right_one` in OnProcessor.lean is the result: the count is the number of cells of the patch, with the biomes that cubiomes finds. It is about a model of the C code:
functions that do the same as the ones in C, which are named in the comments. `measure_right` in Measure.lean says the same for every other way to round, which
includes compilers that put a product and a sum together, as gcc does for tile.c: only if that is possible in all places where the product is used, so a product is one number here.

What it assumes: the constants of one of the two kinds of worlds (`hk`), noises that have places from 0 to 256 and a table that goes on after its end (`World.Ok`), a
target like `plan_init` and `target_init` make it (`Setting` and `ht`), a start in the biome, a patch that is less than 16.77 million cells away from (0, 0) (`Inside`), and that
the measurement ends without reaching the limit for the count (`done` and `whole`).

The files before it, in the order in which they need each other:

- Bits, Fill, Patch: the flood fill in measure.c, with any number of workers
- Tables, Land: the numbers from the C sources, written by export.c
- Tree, Search, Table, Biome: the table of biomes and the closest biome in fast.c, against the tree in cubiomes
- Floats, Single: single precision
- Contest: which of two biomes is closer, by ranges
- Plan: `plan_init` in fast.c
- Cells, Depths: what tile.c finds out about blocks and cells, by ranges
- Tile: whole tiles and the measurement, if every range has the climate from cubiomes in it (`measure_correct`)

That every range has the climate in it depends on how far the numbers in cubiomes and in tile.c can be from the exact ones:

- Reals, Poly, Poly1: slopes, and the largest value of polynomials
- Noise, Weights, Steep, Plane, Field, Bend: a Perlin noise without rounding, how high it can be (`PERLIN_MAX`), how steep, and how much it bends
- Interp, Gap, Off, OffCheck, Grid, Block: the error of a polynomial through 5 x 5 places of a noise, which is the table `OFF` in tile.c
- Round, Processor: every result of a calculation that is possible with rounding, and that those of IEEE 754 are among them
- Mix, Fades, Ways, Perlin, Game: a noise and a climate value in cubiomes
- Sums, World: sums of octaves, and the climate of a world with and without rounding
- Nodes, Lines, CellOff, Quint, Fit, Shift, NodeSum, CellSum, BlockFit: the same in tile.c, and the polynomials of the blocks
- Ranges, CellRange, Enough: the ranges of the climate values, and that `near`, `slack` and `rest` are large enough for them
- Spline, Terrain, Curves, CurvesOk, Levels, Knots, FindDepth: the terrain in cubiomes, and the range that `find_depth` finds for the depth
- Air: where `target_init` says that there are no caves
- Measure: all of it together, for every number that is possible with rounding
- OnProcessor: the same for the numbers that a processor gets
- Reach: the arrays with the lattice points are large enough

`make` checks the proofs and that the numbers are the ones in C, and then it runs the model and the C code on the same input (Replay.lean).

Not in the model: maps of all biomes (`biome` -1 and `step` over 1), how the noises are made from the seed, reading and writing past the end of the other arrays, and memory
that two threads use at once. That cubiomes finds the same biomes as the game isn't part of this either. -/

/-- info: 'MeasureProof.measure_right_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MeasureProof.measure_right_one

/-- info: 'MeasureProof.measure_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MeasureProof.measure_right

/-- info: 'MeasureProof.one_ieee' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MeasureProof.one_ieee

/-- info: 'MeasureProof.add_cells_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MeasureProof.add_cells_fits

/-- info: 'MeasureProof.node_lines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MeasureProof.node_lines

/-- info: 'MeasureProof.shift_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MeasureProof.shift_rows

/-- info: 'MeasureProof.shift_vector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MeasureProof.shift_vector
