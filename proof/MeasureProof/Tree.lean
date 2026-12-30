import MeasureProof.Tables

/-! # The tree of cubiomes

`npDist`, `search` and `climateToBiome` follow `get_np_dist`, `get_resulting_node` and `climateToBiome` in
lib/biomenoise.c for 26.4, with the tree in lib/tables/btree264.h. -/

namespace MeasureProof

/-- The climate of a cell in whole numbers (1/10000), the array `np` of cubiomes:
0 temperature, 1 humidity, 2 continentalness, 3 erosion, 4 depth, 5 weirdness -/
abbrev NP := Nat → Int

/-- `btree264_nodes[i]` -/
def node (i : Nat) : Nat := (Tables.nodeRows.getD (i / 64) []).getD (i % 64) 0

/-- `btree264_param[i]` -/
def param (i : Nat) : Int × Int := Tables.param.getD i (0, 0)

/-- the range of node `idx` in the climate value `i`: `param[node >> 8 * i & 0xff]` -/
def box (idx i : Nat) : Int × Int := param ((node idx >>> (8 * i)) &&& 0xff)

/-- the distance of a number to a range, whose end is outside of it -/
def out (v lo hi : Int) : Int := if v - hi + 1 > 0 then v - hi + 1 else if lo - v > 0 then lo - v else 0

/-- `get_np_dist` -/
def npDist (np : NP) (idx : Nat) : Int :=
  let d := fun i => out (np i) (box idx i).1 (box idx i).2
  d 0 * d 0 + d 1 * d 1 + d 2 * d 2 + d 3 * d 3 + d 4 * d 4 + d 5 * d 5

/-- the nodes that the loop in `get_resulting_node` goes through: `inner`, `inner + step`, ... at most `order` of them -/
def children (inner step : Nat) : List Nat :=
  inner :: ((List.range (Tables.order - 1)).map fun i => inner + (i + 1) * step).takeWhile (· < Tables.len)

/-- `get_resulting_node`. `steps` is what is left of `btree264_steps` from `depth` on, and `first` is false inside of the
loop that takes the next step until `idx + step` is in the tree -/
def search (np : NP) : (steps : List Nat) → (first : Bool) → (idx alt : Nat) → (ds : Int) → Nat
  | [], _, idx, _, _ => idx
  | s :: rest, first, idx, alt, ds =>
    if first && s == 0 then idx
    else if idx + s ≥ Tables.len then search np rest false idx alt ds
    else
      ((children (node idx >>> 48) s).foldl (init := (alt, ds)) fun (leaf, ds) inner =>
        let dsInner := npDist np inner
        if dsInner < ds then
          let leaf2 := search np rest true inner leaf ds
          let dsLeaf2 := if inner = leaf2 then dsInner else npDist np leaf2
          if dsLeaf2 < ds then (leaf2, dsLeaf2) else (leaf, ds)
        else (leaf, ds)).1

/-- the biome of a leaf -/
def biomeOf (idx : Nat) : Nat := (node idx >>> 48) &&& 0xff

/-- `climateToBiome` without `dat`. The distance starts at `(uint64_t)-1` -/
def climateToBiome (np : NP) : Nat := biomeOf (search np Tables.steps true 0 0 (2 ^ 64 - 1))

/-! ## What the search relies on

It only looks below a node that is closer than the best leaf so far. So the ranges of a node have to contain those of
everything below it. -/

/-- the leaves below a node, in the order of the search -/
def leavesOf : (steps : List Nat) → (first : Bool) → (idx : Nat) → List Nat
  | [], _, idx => [idx]
  | s :: rest, first, idx =>
    if first && s == 0 then [idx]
    else if idx + s ≥ Tables.len then leavesOf rest false idx
    else (children (node idx >>> 48) s).flatMap (leavesOf rest true)

/-- all leaves of the tree -/
def leaves : List Nat := leavesOf Tables.steps true 0

/-- the box of `b` is inside of the box of `a` -/
def inside (b a : Nat) : Bool :=
  (List.range 6).all fun i => (box a i).1 ≤ (box b i).1 && (box b i).2 ≤ (box a i).2

/-- the box of every node below `idx` has the boxes of its children in it. The children of `idx` don't have to be in the one
of `idx`, for the root they aren't -/
def nested : (steps : List Nat) → (first : Bool) → (idx : Nat) → Bool
  | [], _, _ => false
  | s :: rest, first, idx =>
    if first && s == 0 then true
    else if idx + s ≥ Tables.len then nested rest false idx
    else (children (node idx >>> 48) s).all fun c => nested rest true c && fits rest true c
where
  /-- the children of `idx` are inside of its box -/
  fits : (steps : List Nat) → (first : Bool) → (idx : Nat) → Bool
  | [], _, _ => false
  | s :: rest, first, idx =>
    if first && s == 0 then true
    else if idx + s ≥ Tables.len then fits rest false idx
    else (children (node idx >>> 48) s).all fun c => inside c idx

theorem nested_step {s idx : Nat} {rest l : List Nat} (h0 : (s == 0) = false) (h1 : ¬ idx + s ≥ Tables.len) (h2 : children (node idx >>> 48) s = l)
    (h : ∀ c ∈ l, nested rest true c = true ∧ nested.fits rest true c = true) : nested (s :: rest) true idx = true := by
  unfold nested
  rw [h0, Bool.and_false, ite_eq_right (by decide), ite_eq_right h1, h2]
  exact List.all_eq_true.2 fun c hc => by rw [(h c hc).1, (h c hc).2]; rfl

/-- some of the subtrees with up to 381 nodes. The kernel needs much less memory for a few at once than for all of them -/
def subtrees (l : List Nat) : Bool := l.all fun c => nested [20, 1, 0] true c && nested.fits [20, 1, 0] true c

theorem subtree {l : List Nat} (h : subtrees l = true) : ∀ c ∈ l, nested [20, 1, 0] true c = true ∧ nested.fits [20, 1, 0] true c = true := fun c hc => by
  have := List.all_eq_true.1 h c hc
  rwa [Bool.and_eq_true] at this

set_option maxRecDepth 100000
theorem subtrees_0 : subtrees [2, 383, 764] = true := by decide +kernel
theorem subtrees_1 : subtrees [1145, 1526, 1907] = true := by decide +kernel
theorem subtrees_2 : subtrees [2288, 2669, 3050] = true := by decide +kernel
theorem subtrees_3 : subtrees [3431, 3812, 4193] = true := by decide +kernel
theorem subtrees_4 : subtrees [4574, 4955, 5336] = true := by decide +kernel
theorem subtrees_5 : subtrees [5717, 6098, 6479] = true := by decide +kernel
theorem subtrees_6 : subtrees [6860, 7242] = true := by decide +kernel
theorem subtrees_7 : subtrees [7623, 8004] = true := by decide +kernel
theorem fits_1 : nested.fits [381, 20, 1, 0] true 1 = true := by decide +kernel
theorem fits_2 : nested.fits [381, 20, 1, 0] true 7241 = true := by decide +kernel

section
attribute [local irreducible] nested nested.fits children node
theorem tree_nested : nested Tables.steps true 0 = true := by
  show nested [7240, 381, 20, 1, 0] true 0 = true
  refine nested_step (l := [1, 7241]) (by decide) (by decide) (by decide +kernel) fun c hc => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · refine ⟨nested_step (l := [2, 383, 764] ++ ([1145, 1526, 1907] ++ ([2288, 2669, 3050] ++ ([3431, 3812, 4193] ++ ([4574, 4955, 5336] ++ ([5717, 6098, 6479] ++ [6860]))))))
      (by decide) (by decide) (by decide +kernel) fun c hc => ?_, fits_1⟩
    simp only [List.mem_append] at hc
    rcases hc with h | h | h | h | h | h | h
    · exact subtree subtrees_0 c h
    · exact subtree subtrees_1 c h
    · exact subtree subtrees_2 c h
    · exact subtree subtrees_3 c h
    · exact subtree subtrees_4 c h
    · exact subtree subtrees_5 c h
    · exact subtree subtrees_6 c (List.mem_cons.2 (Or.inl (List.mem_singleton.1 h)))
  · refine ⟨nested_step (l := [7242] ++ [7623, 8004]) (by decide) (by decide) (by decide +kernel) fun c hc => ?_, fits_2⟩
    rcases List.mem_append.1 hc with h | h
    · exact subtree subtrees_6 c (List.mem_cons_of_mem _ h)
    · exact subtree subtrees_7 c h
end

end MeasureProof
