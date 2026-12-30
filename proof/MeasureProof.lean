import MeasureProof.Measure
import MeasureProof.Processor

/-! # MC-Measure counts the right cells

`measure_right` in Measure.lean is the result. It is about a model of the C code: functions that do the same as the ones in C, which are named in the comments.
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
- Measure: all of it together

`make` checks the proofs and that the numbers are the ones in C, and then it runs the model and the C code on the same input (Replay.lean).

Not in the model: maps of all biomes (`biome` -1 and `step` over 1), how the noises are made from the seed, reading and writing past the end of an array, and memory that
two threads use at once. That cubiomes finds the same biomes as the game isn't part of this either. -/

/-- info: 'MeasureProof.measure_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MeasureProof.measure_right

/-- info: 'MeasureProof.one_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MeasureProof.one_all
