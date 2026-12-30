import MeasureProof.Tree

/-! # The tables of fast.c

`Tables` has the numbers that `build_rules` makes out of the tree. This file checks what `closest` relies on. -/

namespace MeasureProof

/-- the enum in tile.h, the order of the climate values in fast.c and tile.c -/
abbrev T := 0
abbrev H := 1
abbrev C := 2
abbrev E := 3
abbrev W := 4
abbrev D := 5

/-- `NP` in fast.c and `NP_DEPTH`: where these are in the order of cubiomes -/
def place (a : Nat) : Nat := if a = W then 5 else if a = D then 4 else a

/-- `RULES.e[a]` -/
def edges (a : Nat) : List Int := Tables.edges.getD a []
/-- `RULES.lo[a]` and `RULES.hi[a]` -/
def ends (a : Nat) : Int × Int := Tables.ends.getD a (0, 0)

/-- byte `i` of a number -/
def byte (x i : Nat) : Nat := (x >>> (8 * i)) &&& 0xff

/-- `RULES.lut[lut_index(r, t, h, e, w, c)]` -/
def lut (t h e w c : Nat) : Nat := byte (((((Tables.lut.getD t []).getD h []).getD e []).getD w 0)) c

/-- `RULES.cave[k]` -/
structure Cave where
  biome : Nat
  /-- the ranges of temperature, humidity, continentalness, erosion, weirdness and depth -/
  range : List (Int × Int)

def Cave.lo (c : Cave) (a : Nat) : Int := (c.range.getD a (0, 0)).1
def Cave.hi (c : Cave) (a : Nat) : Int := (c.range.getD a (0, 0)).2

def caves : List Cave := Tables.caves.map fun c => ⟨c.1, c.2⟩

/-! ## The table is right

A leaf of the tree that belongs to the surface reaches over whole bands, so the leaves for a combination of bands can be
picked out one climate value after the other. For that `mask` turns a property of the ranges in `param` into a number with
a bit for each of them. -/

/-- the ranges that a surface biome can have in climate value `a`: from the lower end or an edge to an edge or the upper end -/
def proper (a : Nat) (p : Int × Int) : Bool :=
  decide (p.1 < p.2) && (p.1 == (ends a).1 || (edges a).contains p.1) && (p.2 == (ends a).2 || (edges a).contains p.2)

/-- does a range have all of band `b` in it -/
def spans (a : Nat) (p : Int × Int) (b : Nat) : Bool :=
  decide ((edges a).countP (· ≤ p.1) ≤ b) && decide (b ≤ (edges a).countP (· < p.2))

/-- the numbers in `param` as bits of a number -/
def mask (f : Int × Int → Bool) : Nat := Tables.param.foldr (fun p r => 2 * r + (f p).toNat) 0

/-- the part of a node for climate value `i`, in the order of cubiomes -/
def part (node i : Nat) : Nat := (node >>> (8 * i)) &&& 0xff

/-- the nodes that have one of these ranges in climate value `i` -/
def having (m i : Nat) (l : List Nat) : List Nat := l.filter fun n => m.testBit (part n i)

/-- the leaves of the tree, as they are in `btree264_nodes` -/
def leafNodes : List Nat := (Tables.nodeRows.flatten).filter fun n => n >>> 56 == 0xff

/-- the first leaf in a list that has the last climate value right has the biome in the table -/
def tableOk (l : List Nat) : Bool :=
  (List.range 5).all fun t =>
    let l := having (mask fun p => spans T p t) (place T) l
    let r := Tables.lut.getD t []
    (List.range 5).all fun h =>
      let l := having (mask fun p => spans H p h) (place H) l
      let r := r.getD h []
      (List.range 7).all fun e =>
        let l := having (mask fun p => spans E p e) (place E) l
        let r := r.getD e []
        (List.range 15).all fun w =>
          let l := having (mask fun p => spans W p w) (place W) l
          let r := r.getD w 0
          (List.range 7).all fun c =>
            match having (mask fun p => spans C p c) (place C) l with
            | [] => false
            | n :: _ => (n >>> 48) &&& 0xff == byte r c

/-- the leaves with depth `d` -/
def atDepth (d : Int) : List Nat := having (mask (· == (d, d))) (place D) leafNodes

/-- a surface biome at depth 0 or 1, with ranges from edge to edge -/
def isSurface (n : Nat) : Bool :=
  (mask fun p => p == (0, 0) || p == (10000, 10000)).testBit (part n (place D)) &&
    (List.range 5).all fun a => (mask (proper a)).testBit (part n (place a))

/-- the leaf of cave `c` -/
def isCave (c : Cave) (n : Nat) : Bool :=
  (n >>> 48) &&& 0xff == c.biome && (List.range 6).all fun a => (mask (· == (c.lo a, c.hi a))).testBit (part n (place a))

set_option maxRecDepth 100000 in
/-- the search goes through the leaves in the order they have in the table -/
theorem leaves_eq : leaves.map node = leafNodes := by decide +kernel

set_option maxRecDepth 100000 in
/-- `RULES.lut` has the first surface biome of the tree in every combination of bands, and it is the same at both depths -/
theorem table_ok : tableOk (atDepth 0) = true ∧ tableOk (atDepth 10000) = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- every leaf is a surface biome or one of the caves -/
theorem leaf_kinds : (leafNodes.all fun n => isSurface n || caves.any fun c => isCave c n) = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- and every cave is there -/
theorem caves_there : (caves.all fun c => leafNodes.any (isCave c)) = true := by decide +kernel

theorem edges_inside : ∀ a < 5, ∀ e ∈ edges a, (ends a).1 < e ∧ e < (ends a).2 := by decide +kernel

theorem caves_proper : ∀ c ∈ caves, ∀ a < 6, c.lo a ≤ c.hi a := by decide +kernel

end MeasureProof
