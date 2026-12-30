import MeasureProof.Fades

/-! # What is known about a place between two lattice points

`part` puts together all that the rounding of a noise depends on. -/

namespace MeasureProof

theorem fade_mono {a b : Rat} (h : a ≤ b) : fade a ≤ fade b := by
  have := Slope.rise (L := 0) ((Slope.const (a := a) (b := b) 0).sub (fade_slope a b h) h) (fun v h0 h1 => by
    have h2 : 0 ≤ fade1 v := by unfold fade1; exact Rat.mul_nonneg (Rat.mul_nonneg (by decide) (sq_nonneg v)) (sq_nonneg (1 - v))
    grind) h
  grind

/-- the distance to one of the two lattice points, with their weights -/
def mid (x : Rat) : Rat := lerp (fade x) x (1 - x)

theorem mid_eq (x : Rat) : mid x = 1 / 2 - (1 - 2 * x) * (1 - 2 * fade x) / 2 := by unfold mid lerp; grind
theorem fade_12 : fade (1 / 2) = 1 / 2 := by unfold fade; grind

theorem mid_mono {x b : Rat} (h : x ≤ b) (h1 : b ≤ 1 / 2) : mid x ≤ mid b := by
  have a := fade_mono h; have c := fade_mono h1
  rw [fade_12] at c
  rw [mid_eq, mid_eq]
  have := mul_le (a := 1 - 2 * b) (b := 1 - 2 * x) (c := 1 - 2 * fade b) (d := 1 - 2 * fade x) (by grind) (by grind) (by grind) (by grind); grind
theorem mid_mono' {a x : Rat} (h : a ≤ x) (h1 : 1 / 2 ≤ a) : mid x ≤ mid a := by
  have b := fade_mono h; have c := fade_mono h1
  rw [fade_12] at c
  rw [mid_eq, mid_eq]
  have := mul_le (a := 2 * a - 1) (b := 2 * x - 1) (c := 2 * fade a - 1) (d := 2 * fade x - 1) (by grind) (by grind) (by grind) (by grind); grind

/-- for 32 parts of the way: how far `smoothstepf` and `FADE` are off and 2 times the most they can be, in 1/100 (of `u`), and the most of `mid`, in 1/1000 -/
def ways : List (Nat × Nat × Nat) := [(2, 315, 32), (2, 265, 65), (5, 248, 100), (10, 219, 138), (15, 204, 177), (26, 183, 218), (40, 167, 261), (56, 164, 302), (81, 133, 343), (104, 134, 381), (135, 137, 415), (185, 149, 444), (228, 131, 468), (260, 137, 486), (298, 133, 497), (389, 152, 500), (430, 172, 500), (475, 193, 497), (524, 220, 486), (579, 235, 468), (676, 275, 444), (786, 292, 415), (910, 308, 381), (999, 329, 343), (1272, 373, 302), (1412, 390, 261), (1547, 415, 218), (1745, 444, 177), (1909, 463, 138), (2090, 546, 100), (2287, 563, 65), (2556, 614, 32)]
def way (i : Nat) : Nat × Nat × Nat := ways.getD i (0, 0, 0)

theorem way_check : ((List.range 32).all fun i => decide ((gameOff i : Rat) + 200 * fade (((i : Rat) + 1) / 32) ≤ (way i).1) &&
    (decide ((oursOff i : Rat) + 200 * fade (((i : Rat) + 1) / 32) ≤ (way i).2.1) && decide (1000 * mid (((if i < 16 then i + 1 else i : Nat) : Rat) / 32) ≤ (way i).2.2))) = true := by
  decide +kernel

/-- what is known about a place on the way: `i` is its part of 32 -/
structure Part (i : Nat) (x : Rat) : Prop where
  lt : i < 32
  x0 : 0 ≤ x
  x1 : x ≤ 1
  game : ∀ r, smoothstepf all x r → ∃ e, 0 ≤ e ∧ e ≤ 30 ∧ ab (r - fade x) ≤ e * u ∧ e + 2 * fade x ≤ ((way i).1 : Rat) / 100
  ours : ∀ r, FADE all x r → ∃ e, 0 ≤ e ∧ e ≤ 5 ∧ ab (r - fade x) ≤ e * u ∧ e + 2 * fade x ≤ ((way i).2.1 : Rat) / 100 ∧ e ≤ (oursOff i : Rat) / 100
  mid : mid x ≤ ((way i).2.2 : Rat) / 1000

theorem off_top : ∀ i < 32, gameOff i ≤ 3000 ∧ oursOff i ≤ 500 := by decide

theorem partOf {x : Rat} (h0 : 0 ≤ x) (h1 : x ≤ 1) : ∃ i, Part i x := by
  obtain ⟨k, k1, k2, k3⟩ := part_of (n := 256) (by decide) h0 h1
  have e1 : (8 : Rat) * (k / 8 : Nat) ≤ k := by exact_mod_cast (by omega : 8 * (k / 8) ≤ k)
  have e2 : (k : Rat) + 1 ≤ 8 * (k / 8 : Nat) + 8 := by exact_mod_cast (by omega : k + 1 ≤ 8 * (k / 8) + 8)
  have c : ((256 : Nat) : Rat) = 256 := rfl
  have g1 := fun r => Ex.parts_spec (r := r) game_check k1 k2 k3; have g2 := fun r => Ex.parts_spec (r := r) ours_check k1 k2 k3
  have hi : k / 8 < 32 := by omega
  generalize k / 8 = i at *
  have w := List.all_eq_true.1 way_check i (List.mem_range.2 hi)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at w
  obtain ⟨w1, w2, w3⟩ := w
  have lo : (i : Rat) / 32 ≤ x := by rw [c] at k2; grind
  have hh : x ≤ ((i : Rat) + 1) / 32 := by rw [c] at k3; grind
  have f := fade_mono hh
  have t := off_top i hi
  have t1 : ((gameOff i : Nat) : Rat) ≤ (3000 : Nat) := by exact_mod_cast t.1
  have t2 : ((oursOff i : Nat) : Rat) ≤ (500 : Nat) := by exact_mod_cast t.2
  have t3 : (0 : Rat) ≤ gameOff i := by exact_mod_cast Nat.zero_le _
  have t4 : (0 : Rat) ≤ oursOff i := by exact_mod_cast Nat.zero_le _
  have n1 : ((3000 : Nat) : Rat) = 3000 := rfl; have n2 : ((500 : Nat) : Rat) = 500 := rfl
  rw [n1] at t1; rw [n2] at t2
  refine ⟨i, hi, h0, h1, fun r hr => ⟨(gameOff i : Rat) / 100, by grind, by grind, ?_, by grind⟩, fun r hr => ⟨(oursOff i : Rat) / 100, by grind, by grind, ?_, by grind, Rat.le_refl⟩, ?_⟩
  · have := g1 r (smoothstepf_run hr)
    rwa [show Ex.game.val x = fade x by unfold Ex.game fade; simp only [Ex.val]] at this
  · have := g2 r (FADE_run hr)
    rwa [show Ex.ours.val x = fade x by rw [fade_mid]; unfold Ex.ours Ex.mid; simp only [Ex.val]; grind] at this
  · split at w3
    · rename_i h
      have h' : ((i + 1 : Nat) : Rat) ≤ (16 : Nat) := by exact_mod_cast (by omega : i + 1 ≤ 16)
      have n3 : ((16 : Nat) : Rat) = 16 := rfl
      push_cast at w3 h'
      have := mid_mono hh (by grind); grind
    · rename_i h
      have h' : ((16 : Nat) : Rat) ≤ i := by exact_mod_cast (by omega : 16 ≤ i)
      have n3 : ((16 : Nat) : Rat) = 16 := rfl
      have := mid_mono' lo (by rw [n3] at h'; grind); grind

end MeasureProof
