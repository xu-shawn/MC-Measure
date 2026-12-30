import MeasureProof.Tile
import MeasureProof.Plane
import MeasureProof.Grid
import MeasureProof.CellOff

/-! # MC-Measure counts the right cells

`measure_correct` in Tile.lean is the result. The files before it, in the order in which they need each other:

- Bits, Fill, Patch: the flood fill in measure.c, with any number of workers
- Tables: the numbers from the C sources, written by export.c
- Tree, Search, Table, Biome: the table of biomes and the closest biome in fast.c, against the tree in cubiomes
- Floats, Single: single precision
- Contest: which of two biomes is closer, by ranges
- Plan: `plan_init` in fast.c
- Cells, Depths: what tile.c finds out about blocks and cells, by ranges
- Tile: whole tiles and the measurement

and for the numbers that the ranges in tile.c depend on:

- Reals, Poly: slopes, and the largest value of polynomials in a rectangle
- Noise: a Perlin noise, and that it is at most `PERLIN_MAX` (`noise_le`)
- Weights, Steep, Plane: a noise on a plane as a sum over lattice points, and how steep it can be (`plane_slope`)

What is proven is about a model of the C code: functions that do the same as the ones in C, which are named in the comments.
`make` checks the proofs and that the tables are the ones in C, and then it runs the model and the C code on the same numbers
(Replay.lean). Maps of all biomes (`biome` -1 and `step` over 1) are not in it.

It is assumed that every range in tile.c has the number from cubiomes in it (`Views.Sound`), which is what check.c tests, and
that there are no caves where `target_init` says so (`Setting.air`). That cubiomes finds the same biomes as the game isn't
part of this. -/

/-- info: 'MeasureProof.measure_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MeasureProof.measure_correct

/-- info: 'MeasureProof.closest_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MeasureProof.closest_eq

/-- info: 'MeasureProof.noise_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MeasureProof.noise_le

/-- info: 'MeasureProof.plane_slope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MeasureProof.plane_slope
