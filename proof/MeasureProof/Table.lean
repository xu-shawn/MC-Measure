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

/-- the part of the table for band `t` of the temperature: the first leaf in a list that has the last climate value right has the biome that is there -/
def tablePart (l : List Nat) (t : Nat) : Bool :=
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

/-- the first leaf in a list that has the last climate value right has the biome in the table -/
def tableOk (l : List Nat) : Bool := (List.range 5).all (tablePart l)

/-- the leaves with depth `d` -/
def atDepth (d : Int) : List Nat := having (mask (· == (d, d))) (place D) leafNodes

/-- a surface biome at depth 0 or 1, with ranges from edge to edge -/
def isSurface (n : Nat) : Bool :=
  (mask fun p => p == (0, 0) || p == (10000, 10000)).testBit (part n (place D)) &&
    (List.range 5).all fun a => (mask (proper a)).testBit (part n (place a))

/-- the leaf of cave `c` -/
def isCave (c : Cave) (n : Nat) : Bool :=
  (n >>> 48) &&& 0xff == c.biome && (List.range 6).all fun a => (mask (· == (c.lo a, c.hi a))).testBit (part n (place a))

/-! ## The order of the leaves

The kernel gets a few subtrees at a time here, and one part of the table, as it needs much less memory then. -/

theorem flatten_rows : ∀ (rows : List (List Nat)) (n : Nat), (∀ i < n, (rows.getD i []).length = 64) → (rows.getD n []).length ≤ 64 → rows.length = n + 1 →
    rows.flatten = (List.range (64 * n + (rows.getD n []).length)).map fun i => (rows.getD (i / 64) []).getD (i % 64) 0
  | [], _, _, _, h => by simp at h
  | [r], 0, _, h0, _ => by
    have h0 : r.length ≤ 64 := by simpa using h0
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    have h1 : i < r.length := by simpa using h1
    rw [List.getElem_map, List.getElem_range, Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; simp [h1]
  | r :: r' :: rows, 0, _, _, h => by simp at h
  | r :: rows, n + 1, h, h0, hl => by
    have r64 : r.length = 64 := by simpa using h 0 (by omega)
    have ih := flatten_rows rows n (fun i hi => by simpa using h (i + 1) (by omega)) (by simpa using h0) (by simpa using hl)
    have e : 64 * (n + 1) + ((r :: rows).getD (n + 1) []).length = 64 + (64 * n + (rows.getD n []).length) := by simp; omega
    generalize 64 * n + (rows.getD n []).length = M at *
    rw [List.flatten_cons, ih, e, List.range_add, List.map_append, List.map_map]
    congr 1
    · refine List.ext_getElem (by simp [r64]) fun i h1 h2 => ?_
      rw [List.getElem_map, List.getElem_range, Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; simp [h1]
    · refine List.map_congr_left fun i _ => ?_
      show _ = ((r :: rows).getD ((64 + i) / 64) []).getD ((64 + i) % 64) 0
      rw [show (64 + i) / 64 = i / 64 + 1 by omega, show (64 + i) % 64 = i % 64 by omega]; rfl

def isLeaf (n : Nat) : Bool := n >>> 56 == 0xff
/-- the leaves among the `k` nodes from number `a` on -/
def leavesFrom (a k : Nat) : List Nat := ((List.range' a k).map node).filter isLeaf

theorem leavesFrom_add (a k l : Nat) : leavesFrom a (k + l) = leavesFrom a k ++ leavesFrom (a + k) l := by
  unfold leavesFrom; rw [← List.range'_append_1, List.map_append, List.filter_append]

/-- some subtrees, by their first node and how many nodes they have: the search goes through their leaves in this order -/
def inOrder (l : List (Nat × Nat)) : Bool := l.all fun s => (leavesOf [20, 1, 0] true s.1).map node == leavesFrom s.1 s.2

theorem in_order {l : List (Nat × Nat)} (h : inOrder l = true) : ∀ s ∈ l, (leavesOf [20, 1, 0] true s.1).map node = leavesFrom s.1 s.2 := fun s hs =>
  eq_of_beq (List.all_eq_true.1 h s hs)

set_option maxRecDepth 100000
theorem order_0 : inOrder [(2, 381), (383, 381), (764, 381)] = true := by decide +kernel
theorem order_1 : inOrder [(1145, 381), (1526, 381), (1907, 381)] = true := by decide +kernel
theorem order_2 : inOrder [(2288, 381), (2669, 381), (3050, 381)] = true := by decide +kernel
theorem order_3 : inOrder [(3431, 381), (3812, 381), (4193, 381)] = true := by decide +kernel
theorem order_4 : inOrder [(4574, 381), (4955, 381), (5336, 381)] = true := by decide +kernel
theorem order_5 : inOrder [(5717, 381), (6098, 381), (6479, 381)] = true := by decide +kernel
theorem order_6 : inOrder [(6860, 381), (7242, 381)] = true := by decide +kernel
theorem order_7 : inOrder [(7623, 381), (8004, 15)] = true := by decide +kernel

theorem leafNodes_eq : leafNodes = leavesFrom 0 8019 := by
  have h : Tables.nodeRows.flatten = (List.range 8019).map node := by
    have a : (Tables.nodeRows.length == 126 && (List.range 125).all fun i => (Tables.nodeRows.getD i []).length == 64) = true := by decide +kernel
    have b : (Tables.nodeRows.getD 125 []).length = 19 := by decide +kernel
    rw [Bool.and_eq_true] at a
    have := flatten_rows Tables.nodeRows 125 (fun i hi => by simpa using List.all_eq_true.1 a.2 i (List.mem_range.2 hi)) (by omega) (by simpa using a.1)
    rwa [b] at this
  unfold leafNodes leavesFrom
  rw [h, ← List.range_eq_range']; rfl

/-- all subtrees, those of the first node below the root and those of the second one -/
def firstTrees : List (Nat × Nat) := [(2, 381), (383, 381), (764, 381), (1145, 381), (1526, 381), (1907, 381), (2288, 381), (2669, 381), (3050, 381), (3431, 381), (3812, 381), (4193, 381), (4574, 381), (4955, 381), (5336, 381), (5717, 381), (6098, 381), (6479, 381), (6860, 381)]
def secondTrees : List (Nat × Nat) := [(7242, 381), (7623, 381), (8004, 15)]

theorem trees_in_order : ∀ s ∈ firstTrees ++ secondTrees, (leavesOf [20, 1, 0] true s.1).map node = leavesFrom s.1 s.2 := by
  have e : firstTrees ++ secondTrees = [(2, 381), (383, 381), (764, 381)] ++ ([(1145, 381), (1526, 381), (1907, 381)] ++ ([(2288, 381), (2669, 381), (3050, 381)] ++ ([(3431, 381), (3812, 381), (4193, 381)] ++ ([(4574, 381), (4955, 381), (5336, 381)] ++ ([(5717, 381), (6098, 381), (6479, 381)] ++ ([(6860, 381), (7242, 381)] ++ ([(7623, 381), (8004, 15)]))))))) := rfl
  rw [e]
  intro s hs
  simp only [List.mem_append] at hs
  rcases hs with h | h | h | h | h | h | h | h
  · exact in_order order_0 s h
  · exact in_order order_1 s h
  · exact in_order order_2 s h
  · exact in_order order_3 s h
  · exact in_order order_4 s h
  · exact in_order order_5 s h
  · exact in_order order_6 s h
  · exact in_order order_7 s h

theorem leavesOf_step {s idx : Nat} {rest l : List Nat} (h0 : (s == 0) = false) (h1 : ¬ idx + s ≥ Tables.len) (h2 : children (node idx >>> 48) s = l) : leavesOf (s :: rest) true idx = l.flatMap (leavesOf rest true) := by
  conv => lhs; unfold leavesOf
  rw [h0, Bool.and_false, ite_eq_right (by decide), ite_eq_right h1, h2]

/-- subtrees that follow each other have all leaves of their nodes -/
theorem leavesFrom_trees : ∀ (l : List (Nat × Nat)) (a : Nat), (∀ s ∈ l, (leavesOf [20, 1, 0] true s.1).map node = leavesFrom s.1 s.2) → (l.foldl (fun (o : Option Nat) s => o.bind fun b => if s.1 = b then some (b + s.2) else none) (some a)) ≠ none →
    ((l.map (·.1)).flatMap (leavesOf [20, 1, 0] true)).map node = leavesFrom a (l.map (·.2)).sum
  | [], a, _, _ => by simp [leavesFrom]
  | (b, k) :: l, a, h, h2 => by
    rw [List.foldl_cons] at h2
    by_cases e : b = a
    · subst e
      have ih := leavesFrom_trees l (b + k) (fun s hs => h s (List.mem_cons_of_mem _ hs)) (by simpa using h2)
      rw [List.map_cons, List.flatMap_cons, List.map_append, ih, h _ List.mem_cons_self, List.map_cons, List.sum_cons, leavesFrom_add]
    · refine absurd ?_ h2
      have none_ : ∀ l : List (Nat × Nat), l.foldl (fun (o : Option Nat) s => o.bind fun b => if s.1 = b then some (b + s.2) else none) none = none := by
        intro l; induction l with
        | nil => rfl
        | cons _ _ ih => exact ih
      simp only [Option.bind_some, e, ite_false]; exact none_ l

theorem leaves_split : leavesFrom 0 8019 = leavesFrom 2 7239 ++ leavesFrom 7242 777 := by
  have e : 8019 = 2 + (7239 + (1 + 777)) := rfl
  have h0 : leavesFrom 0 2 = [] := by decide +kernel
  have h1 : leavesFrom 7241 1 = [] := by decide +kernel
  rw [e, leavesFrom_add 0, leavesFrom_add (0 + 2), leavesFrom_add (0 + 2 + 7239), h0, List.nil_append]
  simp only [Nat.reduceAdd, h1, List.nil_append]

theorem leaves_first : leaves = leavesOf [381, 20, 1, 0] true 1 ++ leavesOf [381, 20, 1, 0] true 7241 := by
  have h := leavesOf_step (s := 7240) (idx := 0) (rest := [381, 20, 1, 0]) (l := [1, 7241]) (by decide) (by decide) (by decide +kernel)
  rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil] at h
  exact h

/-- the search goes through the leaves in the order they have in the table -/
theorem leaves_eq : leaves.map node = leafNodes := by
  have b : leavesOf [381, 20, 1, 0] true 1 = (firstTrees.map (·.1)).flatMap (leavesOf [20, 1, 0] true) := leavesOf_step (by decide) (by decide) (by decide +kernel)
  have c : leavesOf [381, 20, 1, 0] true 7241 = (secondTrees.map (·.1)).flatMap (leavesOf [20, 1, 0] true) := leavesOf_step (by decide) (by decide) (by decide +kernel)
  have f := leavesFrom_trees firstTrees 2 (fun s hs => trees_in_order s (List.mem_append_left _ hs)) (by decide)
  have g := leavesFrom_trees secondTrees 7242 (fun s hs => trees_in_order s (List.mem_append_right _ hs)) (by decide)
  have e1 : (firstTrees.map (·.2)).sum = 7239 := by decide
  have e2 : (secondTrees.map (·.2)).sum = 777 := by decide
  rw [e1] at f; rw [e2] at g
  rw [leaves_first, b, c, List.map_append, f, g, leafNodes_eq, leaves_split]

theorem part_0_0 : tablePart (atDepth 0) 0 = true := by decide +kernel
theorem part_0_1 : tablePart (atDepth 0) 1 = true := by decide +kernel
theorem part_0_2 : tablePart (atDepth 0) 2 = true := by decide +kernel
theorem part_0_3 : tablePart (atDepth 0) 3 = true := by decide +kernel
theorem part_0_4 : tablePart (atDepth 0) 4 = true := by decide +kernel
theorem part_1_0 : tablePart (atDepth 10000) 0 = true := by decide +kernel
theorem part_1_1 : tablePart (atDepth 10000) 1 = true := by decide +kernel
theorem part_1_2 : tablePart (atDepth 10000) 2 = true := by decide +kernel
theorem part_1_3 : tablePart (atDepth 10000) 3 = true := by decide +kernel
theorem part_1_4 : tablePart (atDepth 10000) 4 = true := by decide +kernel

/-- `RULES.lut` has the first surface biome of the tree in every combination of bands, and it is the same at both depths -/
theorem table_ok : tableOk (atDepth 0) = true ∧ tableOk (atDepth 10000) = true := by
  constructor <;> refine List.all_eq_true.2 fun t ht => ?_
  all_goals
    have ht := List.mem_range.1 ht
    rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4) with rfl | rfl | rfl | rfl | rfl
  · exact part_0_0
  · exact part_0_1
  · exact part_0_2
  · exact part_0_3
  · exact part_0_4
  · exact part_1_0
  · exact part_1_1
  · exact part_1_2
  · exact part_1_3
  · exact part_1_4

/-- every leaf is a surface biome or one of the caves -/
theorem leaf_kinds : (leafNodes.all fun n => isSurface n || caves.any fun c => isCave c n) = true := by decide +kernel

/-- and every cave is there -/
theorem caves_there : (caves.all fun c => leafNodes.any (isCave c)) = true := by decide +kernel

theorem edges_inside : ∀ a < 5, ∀ e ∈ edges a, (ends a).1 < e ∧ e < (ends a).2 := by decide +kernel

theorem caves_proper : ∀ c ∈ caves, ∀ a < 6, c.lo a ≤ c.hi a := by decide +kernel

end MeasureProof
