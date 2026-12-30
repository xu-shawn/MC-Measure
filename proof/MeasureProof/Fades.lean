import MeasureProof.Round
import MeasureProof.Plane

/-! # The rounding of the way between two lattice points

`smoothstepf` in cubiomes and `FADE` in tile.c, for every number from 0 to 1. How much they are off depends on the number, `gameOff` and `oursOff`
have limits for 32 parts. -/

namespace MeasureProof

section
variable {m : Type → Type} [Monad m] (A : Arith m)

/-- `smoothstepf` in lib/biomenoise.c: `x * x * x * (x * (x * 6.0F - 15.0F) + 10.0F)` -/
def smoothstepf (x : Rat) : m Rat := do
  let a ← A.mul (← A.mul x x) x
  let b ← A.sub (← A.mul x 6) 15
  let c ← A.add (← A.mul x b) 10
  A.mul a c

/-- `FADE` in tile.c: `(t - 0.5f) * ((t - 0.5f) * (t - 0.5f) * ((t - 0.5f) * (t - 0.5f) * 6.0f - 5.0f) + 1.875f) + 0.5f` -/
def FADE (t : Rat) : m Rat := do
  let s ← A.sub t (1 / 2)
  let q ← A.mul s s
  let a ← A.sub (← A.mul q 6) 5
  let b ← A.add (← A.mul q a) (15 / 8)
  A.add (← A.mul s b) (1 / 2)
end

namespace Ex
def game : Ex := .mul (.mul (.mul .x .x) .x) (.add (.mul .x (.sub (.mul .x (.num 6)) (.num 15))) (.num 10))
def mid : Ex := .sub .x (.num (1 / 2))
def ours : Ex := .add (.mul mid (.add (.mul (.mul mid mid) (.sub (.mul (.mul mid mid) (.num 6)) (.num 5))) (.num (15 / 8)))) (.num (1 / 2))
end Ex

/-- in 1/100 of `u` -/
def gameOff (i : Nat) : Nat := [1, 1, 3, 6, 9, 16, 25, 35, 53, 67, 89, 129, 162, 183, 209, 289, 318, 351, 389, 434, 521, 622, 737, 819, 1086, 1221, 1352, 1548, 1710, 1890, 2087, 2356].getD i 0
def oursOff (i : Nat) : Nat := [314, 264, 246, 215, 198, 173, 152, 143, 105, 97, 91, 93, 65, 60, 44, 52, 60, 69, 85, 90, 120, 128, 135, 149, 187, 199, 220, 247, 264, 346, 363, 414].getD i 0

theorem game_check0 : Ex.game.parts 256 (fun i => gameOff (i / 8)) 0 64 = true := by decide +kernel
theorem game_check1 : Ex.game.parts 256 (fun i => gameOff (i / 8)) 64 64 = true := by decide +kernel
theorem game_check2 : Ex.game.parts 256 (fun i => gameOff (i / 8)) 128 64 = true := by decide +kernel
theorem game_check3 : Ex.game.parts 256 (fun i => gameOff (i / 8)) 192 64 = true := by decide +kernel
theorem ours_check0 : Ex.ours.parts 256 (fun i => oursOff (i / 8)) 0 64 = true := by decide +kernel
theorem ours_check1 : Ex.ours.parts 256 (fun i => oursOff (i / 8)) 64 64 = true := by decide +kernel
theorem ours_check2 : Ex.ours.parts 256 (fun i => oursOff (i / 8)) 128 64 = true := by decide +kernel
theorem ours_check3 : Ex.ours.parts 256 (fun i => oursOff (i / 8)) 192 64 = true := by decide +kernel
theorem game_part {i : Nat} (hi : i < 256) {x : Rat} (h0 : (i : Rat) / (256 : Nat) ≤ x) (h1 : x ≤ ((i : Rat) + 1) / (256 : Nat)) {r : Rat} (hr : Ex.game.run x r) :
    ab (r - Ex.game.val x) ≤ (gameOff (i / 8) : Rat) / 100 * u := by
  rcases (by omega : i < 64 ∨ (64 ≤ i ∧ i < 128) ∨ (128 ≤ i ∧ i < 192) ∨ (192 ≤ i ∧ i < 256)) with h | h | h | h
  · exact Ex.parts_spec game_check0 (by omega) h0 h1 hr
  · exact Ex.parts_spec game_check1 h h0 h1 hr
  · exact Ex.parts_spec game_check2 h h0 h1 hr
  · exact Ex.parts_spec game_check3 h h0 h1 hr
theorem ours_part {i : Nat} (hi : i < 256) {x : Rat} (h0 : (i : Rat) / (256 : Nat) ≤ x) (h1 : x ≤ ((i : Rat) + 1) / (256 : Nat)) {r : Rat} (hr : Ex.ours.run x r) :
    ab (r - Ex.ours.val x) ≤ (oursOff (i / 8) : Rat) / 100 * u := by
  rcases (by omega : i < 64 ∨ (64 ≤ i ∧ i < 128) ∨ (128 ≤ i ∧ i < 192) ∨ (192 ≤ i ∧ i < 256)) with h | h | h | h
  · exact Ex.parts_spec ours_check0 (by omega) h0 h1 hr
  · exact Ex.parts_spec ours_check1 h h0 h1 hr
  · exact Ex.parts_spec ours_check2 h h0 h1 hr
  · exact Ex.parts_spec ours_check3 h h0 h1 hr

theorem Sum.near {a b r : Rat} (h : Sum a b r) : Rounds (a + b) r := h.1

theorem smoothstepf_run {x r : Rat} (h : smoothstepf all x r) : Ex.game.run x r := by
  obtain ⟨a0, h0, a, h1, b0, h2, b, h3, c0, h4, c, h5, h6⟩ := h
  exact ⟨a, c, ⟨a0, x, ⟨x, x, rfl, rfl, h0⟩, rfl, h1⟩, ⟨c0, 10, ⟨x, b, rfl, ⟨b0, 15, ⟨x, 6, rfl, rfl, h2⟩, rfl, h3⟩, h4⟩, rfl, h5.near⟩, h6⟩

theorem FADE_run {x r : Rat} (h : FADE all x r) : Ex.ours.run x r := by
  obtain ⟨s, h0, q, h1, a0, h2, a, h3, b0, h4, b, h5, c, h6, h7⟩ := h
  have hs : Ex.mid.run x s := ⟨x, 1 / 2, rfl, rfl, h0⟩
  have hq : (Ex.mul .mid .mid).run x q := ⟨s, s, hs, hs, h1⟩
  exact ⟨c, 1 / 2, ⟨s, b, hs, ⟨b0, 15 / 8, ⟨q, a, hq, ⟨a0, 5, ⟨q, 6, hq, rfl, h2⟩, rfl, h3⟩, h4⟩, rfl, h5.near⟩, h6⟩, rfl, h7.near⟩

/-- which of `n` equal parts of the numbers from 0 to 1 -/
theorem part_of {n : Nat} (hn : 0 < n) {x : Rat} (h0 : 0 ≤ x) (h1 : x ≤ 1) : ∃ i < n, (i : Rat) / n ≤ x ∧ x ≤ ((i : Rat) + 1) / n := by
  have n0 : (0 : Rat) < n := by exact_mod_cast hn
  obtain ⟨k, k1, k2, k3⟩ := cell_of (n := n + 1) (u := x * n) (by omega) (Rat.mul_nonneg h0 (Rat.le_of_lt n0)) (by
    have := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt n0); push_cast; grind)
  refine ⟨k, by omega, ?_, ?_⟩
  · refine le_of_mul_le n0 ?_; rw [show (n : Rat) * ((k : Rat) / n) = k by rw [Rat.mul_comm]; exact Rat.div_mul_cancel (by grind)]; grind
  · refine le_of_mul_le n0 ?_; rw [show (n : Rat) * (((k : Rat) + 1) / n) = k + 1 by rw [Rat.mul_comm]; exact Rat.div_mul_cancel (by grind)]; grind

end MeasureProof
