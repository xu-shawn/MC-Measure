import MeasureProof.OffCheck

/-! # What the table `OFF` in tile.c says -/

namespace MeasureProof

theorem off_all : ∀ {R m : Nat} (second : Bool), (R = 2 ∧ 2 ≤ m ∧ m ≤ 9) ∨ (R = 1 ∧ 4 ≤ m ∧ m ≤ 9) →
    rowOk (gridQ second * 1048576) (gridS m second) R (offRow R m) (parts R m second) = true := by
  intro R m second h
  rcases h with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
  · have hm : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 := by omega
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases second
    · exact off_4_2_a
    · exact off_4_2_b
    · exact off_4_3_a
    · exact off_4_3_b
    · exact off_4_4_a
    · exact off_4_4_b
    · exact off_4_5_a
    · exact off_4_5_b
    · exact off_4_6_a
    · exact off_4_6_b
    · exact off_4_7_a
    · exact off_4_7_b
    · exact off_4_8_a
    · exact off_4_8_b
    · exact off_4_9_a
    · exact off_4_9_b
  · have hm : m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 := by omega
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> cases second
    · exact off_8_4_a
    · exact off_8_4_b
    · exact off_8_5_a
    · exact off_8_5_b
    · exact off_8_6_a
    · exact off_8_6_b
    · exact off_8_7_a
    · exact off_8_7_b
    · exact off_8_8_a
    · exact off_8_8_b
    · exact off_8_9_a
    · exact off_8_9_b

/-- the distance between nodes -/
def gridStep (m : Nat) (second : Bool) : Rat := (if second then 337 / 331 else 1) * (1 / 2 ^ m)

/-- **The error of the polynomials along one direction is at most what the table has**: for nodes `gridStep m second` apart, the middle one at `t` in its
lattice cell, up to 8 cells from it. The C code finds the bin `k` with a rounded number, so `t` can be a bit outside of it -/
theorem grid_off {R m k : Nat} {second : Bool} (hR : (R = 2 ∧ 2 ≤ m ∧ m ≤ 9) ∨ (R = 1 ∧ 4 ≤ m ∧ m ≤ 9)) (hk : k ≤ 64) {t x : Rat}
    (h0 : (k : Rat) / 64 - 1 / 1048576 ≤ t) (h1 : t ≤ ((k : Rat) + 1) / 64 + 1 / 1048576) (h2 : t ≤ 1 + 1 / 1048576) (x0 : -(R : Rat) ≤ x) (x1 : x ≤ R) :
    fault t (gridStep m second) x ≤ (((offRow R m).getD (foldBin k) 0 : Nat) : Rat) / 100000 := by
  have hQ : 0 < gridQ second := by unfold gridQ; split <;> decide
  have hS : 0 < gridS m second := by unfold gridS; exact Nat.mul_pos (by split <;> decide) (Nat.pow_pos (by decide))
  have e : gridStep m second = (gridS m second : Rat) / (gridQ second * 1048576 : Nat) := by
    have hm : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 := by omega
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases second <;> decide +kernel
  rw [e]
  exact row_spec hQ hS (by omega) (off_all second hR) hk h0 h1 h2 x0 x1

end MeasureProof
