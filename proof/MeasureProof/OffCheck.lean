import MeasureProof.Off

/-! # The table `OFF` in tile.c is right

The kernel of Lean checks all rows here, for every distance between nodes that there is: `2^-m` lattice cells, or 337/331 of that for the
second half of a noise. Grid.lean says what that means. A row that is for "or less" is checked for every length that some noise has. -/

namespace MeasureProof

/-- the row of the table for this distance: `e` in `fit_nodes`. `R` is 2 for nodes every 4 cells and 1 for nodes every 8 cells: that many nodes
are 8 cells -/
def offRow (R m : Nat) : List Nat := Tables.off.getD (if R = 2 then min (m - 2) 4 else min (m + 1) 7) []

/-- how many parts the bins are cut into. This is only a help for the calculation -/
def parts (R m : Nat) (second : Bool) : List Nat :=
  match R, m, second with
  | 2, 2, false => [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  | 2, 2, true => [2, 2, 2, 2, 2, 1, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2]
  | 2, 3, false => [2, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3]
  | 2, 3, true => [2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 4, 4, 3, 3, 4, 4, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 7]
  | 2, 4, false => [3, 3, 4, 3, 3, 3, 3, 4, 7]
  | 2, 4, true => [5, 5, 5, 5, 5, 6, 7, 6, 9]
  | 2, 5, false => [5, 5, 5, 5, 7]
  | 2, 5, true => [7, 7, 7, 7, 7]
  | 2, 6, false => [5, 5, 6]
  | 2, 6, true => [6, 6, 6]
  | 2, 7, false => [2, 2]
  | 2, 7, true => [2, 2]
  | 2, 8, false => [2]
  | 2, 8, true => [2]
  | 2, 9, false => [1]
  | 2, 9, true => [1]
  | 1, 4, false => [3, 3, 3, 3, 3, 3, 4, 6, 6]
  | 1, 4, true => [5, 4, 4, 4, 6, 6, 6, 7, 7]
  | 1, 5, false => [4, 3, 3, 5, 6]
  | 1, 5, true => [6, 4, 4, 5, 6]
  | 1, 6, false => [4, 4, 4]
  | 1, 6, true => [4, 4, 4]
  | 1, 7, false => [2, 2]
  | 1, 7, true => [2, 2]
  | 1, 8, false => [1]
  | 1, 8, true => [1]
  | 1, 9, false => [1]
  | 1, 9, true => [1]
  | _, _, _ => []

/-- the distance between nodes, in lattice cells, is `gridS m second / gridQ second` -/
def gridQ (second : Bool) : Nat := if second then 331 else 1
def gridS (m : Nat) (second : Bool) : Nat := (if second then 337 else 1) * 2 ^ (20 - m)

/-- some bins of a row, `k` of them from `i` on. The kernel needs much less memory for a few at once than for all of them -/
noncomputable def binsOk (Q S R : Nat) (p n : List Nat) (i k : Nat) : Bool :=
  (List.range' i k).all fun b => cond (Nat.beq (n.getD b 0) 0) (smoothOk ((S : Rat) / Q) R (p.getD b 0) ((b : Rat) / 64 - 1 / 1048576) (((b : Rat) + 1) / 64 + 1 / 1048576))
    (binOk Q S R (p.getD b 0) b (n.getD b 0))

theorem row_of {Q S R : Nat} {p n : List Nat} (h0 : binsOk Q S R p n 0 4 = true) (h1 : binsOk Q S R p n 4 4 = true) (h2 : binsOk Q S R p n 8 4 = true) (h3 : binsOk Q S R p n 12 4 = true)
    (h4 : binsOk Q S R p n 16 4 = true) (h5 : binsOk Q S R p n 20 4 = true) (h6 : binsOk Q S R p n 24 4 = true) (h7 : binsOk Q S R p n 28 4 = true) : rowOk Q S R p n = true := by
  refine List.all_eq_true.2 fun b hb => ?_
  have hb := List.mem_range.1 hb
  have get : ∀ {i}, binsOk Q S R p n i 4 = true → i ≤ b → b < i + 4 → _ := fun h a c => List.all_eq_true.1 h b (List.mem_range'_1.2 ⟨a, c⟩)
  rcases (by omega : b < 4 ∨ (4 ≤ b ∧ b < 8) ∨ (8 ≤ b ∧ b < 12) ∨ (12 ≤ b ∧ b < 16) ∨ (16 ≤ b ∧ b < 20) ∨ (20 ≤ b ∧ b < 24) ∨ (24 ≤ b ∧ b < 28) ∨ (28 ≤ b ∧ b < 32)) with h | h | h | h | h | h | h | h
  · exact get h0 (by omega) (by omega)
  · exact get h1 h.1 h.2
  · exact get h2 h.1 h.2
  · exact get h3 h.1 h.2
  · exact get h4 h.1 h.2
  · exact get h5 h.1 h.2
  · exact get h6 h.1 h.2
  · exact get h7 h.1 h.2

/-- the bins in eight parts -/
macro "by_bins" : tactic => `(tactic| exact row_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem off_4_2_a : rowOk (gridQ false * 1048576) (gridS 2 false) 2 (offRow 2 2) (parts 2 2 false) = true := by by_bins
theorem off_4_2_b : rowOk (gridQ true * 1048576) (gridS 2 true) 2 (offRow 2 2) (parts 2 2 true) = true := by by_bins
theorem off_4_3_a : rowOk (gridQ false * 1048576) (gridS 3 false) 2 (offRow 2 3) (parts 2 3 false) = true := by by_bins
theorem off_4_3_b : rowOk (gridQ true * 1048576) (gridS 3 true) 2 (offRow 2 3) (parts 2 3 true) = true := by by_bins
theorem off_4_4_a : rowOk (gridQ false * 1048576) (gridS 4 false) 2 (offRow 2 4) (parts 2 4 false) = true := by by_bins
theorem off_4_4_b : rowOk (gridQ true * 1048576) (gridS 4 true) 2 (offRow 2 4) (parts 2 4 true) = true := by by_bins
theorem off_4_5_a : rowOk (gridQ false * 1048576) (gridS 5 false) 2 (offRow 2 5) (parts 2 5 false) = true := by by_bins
theorem off_4_5_b : rowOk (gridQ true * 1048576) (gridS 5 true) 2 (offRow 2 5) (parts 2 5 true) = true := by by_bins
theorem off_4_6_a : rowOk (gridQ false * 1048576) (gridS 6 false) 2 (offRow 2 6) (parts 2 6 false) = true := by by_bins
theorem off_4_6_b : rowOk (gridQ true * 1048576) (gridS 6 true) 2 (offRow 2 6) (parts 2 6 true) = true := by by_bins
theorem off_4_7_a : rowOk (gridQ false * 1048576) (gridS 7 false) 2 (offRow 2 7) (parts 2 7 false) = true := by by_bins
theorem off_4_7_b : rowOk (gridQ true * 1048576) (gridS 7 true) 2 (offRow 2 7) (parts 2 7 true) = true := by by_bins
theorem off_4_8_a : rowOk (gridQ false * 1048576) (gridS 8 false) 2 (offRow 2 8) (parts 2 8 false) = true := by by_bins
theorem off_4_8_b : rowOk (gridQ true * 1048576) (gridS 8 true) 2 (offRow 2 8) (parts 2 8 true) = true := by by_bins
theorem off_4_9_a : rowOk (gridQ false * 1048576) (gridS 9 false) 2 (offRow 2 9) (parts 2 9 false) = true := by by_bins
theorem off_4_9_b : rowOk (gridQ true * 1048576) (gridS 9 true) 2 (offRow 2 9) (parts 2 9 true) = true := by by_bins
theorem off_8_4_a : rowOk (gridQ false * 1048576) (gridS 4 false) 1 (offRow 1 4) (parts 1 4 false) = true := by by_bins
theorem off_8_4_b : rowOk (gridQ true * 1048576) (gridS 4 true) 1 (offRow 1 4) (parts 1 4 true) = true := by by_bins
theorem off_8_5_a : rowOk (gridQ false * 1048576) (gridS 5 false) 1 (offRow 1 5) (parts 1 5 false) = true := by by_bins
theorem off_8_5_b : rowOk (gridQ true * 1048576) (gridS 5 true) 1 (offRow 1 5) (parts 1 5 true) = true := by by_bins
theorem off_8_6_a : rowOk (gridQ false * 1048576) (gridS 6 false) 1 (offRow 1 6) (parts 1 6 false) = true := by by_bins
theorem off_8_6_b : rowOk (gridQ true * 1048576) (gridS 6 true) 1 (offRow 1 6) (parts 1 6 true) = true := by by_bins
theorem off_8_7_a : rowOk (gridQ false * 1048576) (gridS 7 false) 1 (offRow 1 7) (parts 1 7 false) = true := by by_bins
theorem off_8_7_b : rowOk (gridQ true * 1048576) (gridS 7 true) 1 (offRow 1 7) (parts 1 7 true) = true := by by_bins
theorem off_8_8_a : rowOk (gridQ false * 1048576) (gridS 8 false) 1 (offRow 1 8) (parts 1 8 false) = true := by by_bins
theorem off_8_8_b : rowOk (gridQ true * 1048576) (gridS 8 true) 1 (offRow 1 8) (parts 1 8 true) = true := by by_bins
theorem off_8_9_a : rowOk (gridQ false * 1048576) (gridS 9 false) 1 (offRow 1 9) (parts 1 9 false) = true := by by_bins
theorem off_8_9_b : rowOk (gridQ true * 1048576) (gridS 9 true) 1 (offRow 1 9) (parts 1 9 true) = true := by by_bins

end MeasureProof
