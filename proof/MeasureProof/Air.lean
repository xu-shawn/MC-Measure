import MeasureProof.FindDepth
import MeasureProof.Enough

/-! # No caves in the air

`target_init` says that there are no caves at the heights where the depth can't be more than -2, and not more than -10000 where weirdness is over 1.25 or
under -1.25. `no_caves_here` says that this is right for what cubiomes calculates. It takes 1.501 for the highest terrain, and 0.5 for the highest where weirdness
is like that. (In fast.c it is 0.42.) -/

namespace MeasureProof

/-- `t->depth` in `target_init` -/
def mayCave {m : Type → Type} [Monad m] (A : Arith m) (d0 : Rat) : m Bool := do
  let a ← A.add d0 (← A.mul 10000 (bin Tables.highest))
  let b ← A.add2 d0 (← A.mul2 10000 (toDouble (42 / 100)))
  return decide (a > -2) || decide (b > -10000)

theorem highest_val : bin Tables.highest = 3 / 2 := by decide +kernel

/-- a curve where the ridges are under -0.749 -/
def valleyOk (k : Nat) : Bool := (-6 :: (-749 / 1000) :: (turnsOf k).filter fun t => decide (t ≤ -749 / 1000)).all fun x => decide (curveX k x ≤ 1 / 2 - 10 * u)
theorem valley_ok : (List.range 27).all valleyOk = true := by decide +kernel

theorem valley_curve {k : Nat} (h : k < 27) {r : Rat} (h0 : -6 ≤ r) (h1 : r ≤ -749 / 1000) : curveX k r ≤ 1 / 2 := by
  have b := valley_ok
  rw [List.all_eq_true] at b
  have b := b k (List.mem_range.2 h)
  unfold valleyOk at b
  rw [List.all_eq_true] at b
  have c := curves_ok k h
  unfold curveOk at c; rw [Bool.and_eq_true, Bool.and_eq_true] at c
  obtain ⟨_, ⟨q, q1, q2⟩⟩ := (bends_spec c.1.1 u0 (by decide +kernel) c.1.2).1.stops (lo := -6) (hi := -749 / 1000) (by decide) h0 h1 (by decide +kernel)
  have : q ∈ -6 :: (-749 / 1000) :: (turnsOf k).filter fun t => decide (t ≤ -749 / 1000) := by
    rcases q1 with rfl | rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_filter.2 ⟨h.1, decide_eq_true (Rat.le_of_lt h.2.2)⟩))
  have := b q this
  rw [decide_eq_true_eq] at this
  grind

theorem valley {c e r : Rat} (h0 : -6 ≤ r) (h1 : r ≤ -749 / 1000) : -2801 / 1000 ≤ landX c e r ∧ landX c e r ≤ 1 / 2 := by
  have top : -749 / 1000 ≤ topRidge := by decide +kernel
  refine smooth_range (by decide +kernel) fun p hp => ?_
  have i := numbers_ok.1 p hp
  exact smooth_range i.2 fun q hq => ⟨(curve_most (numbers_ok.2 p.2 i.1 q hq) h0 (Rat.le_trans h1 top)).1, valley_curve (numbers_ok.2 p.2 i.1 q hq) h0 h1⟩

/-- `target_init` finds this for heights from 256 on -/
theorem high_up {y : Int} {d0 : Rat} (h0 : depth0 all y d0) (h : mayCave all d0 false) : 256 ≤ height y := by
  obtain ⟨a, ha, s, hs, _, _, b, _, h⟩ := h
  have h : false = (decide (s > -2) || decide (b > -10000)) := h
  have hs' : s ≤ -2 := by
    have := (Bool.or_eq_false_iff.1 h.symm).1
    have := of_decide_eq_false this; grind
  rw [highest_val] at ha
  have A := near_of_exact ha (by decide +kernel)
  have D := depth0_off h0
  have fit : depth0Est.m + depth0Est.e ≤ 30000 ∧ depth0Est.e ≤ 1 / 100 := by decide +kernel
  have k0 : u * ab (10000 * (3 / 2)) + speck ≤ 1 / 100 := by decide +kernel
  have a1 := ab_le.1 A
  have d1 := D.abs
  have d2 := ab_le.1 D.off
  have most : ab (d0 + a) ≤ 60000 := by have := ab_le.1 (Rat.le_trans d1 fit.1); rw [ab_le]; constructor <;> grind
  have B := ab_le.1 (hs.1.part (by grind))
  have k1 := Rat.mul_le_mul_of_nonneg_left most u0
  have k2 : u * 60000 + speck ≤ 1 / 100 := by decide +kernel
  have key : ((252 : Int) : Rat) < (height y : Int) := by show (252 : Rat) < _; grind
  have key : 252 < height y := Rat.intCast_lt_intCast.1 key
  unfold height at key ⊢; omega

/-- **Where `t->depth` is 0 there are no caves.** `f` are the climate values in cubiomes, `v` the same times 10000 and `d` the depth -/
theorem no_caves_here {y : Int} {d0 : Rat} (h0 : depth0 all y d0) (h : mayCave all d0 false) {f v : Nat → Rat} (hv : all.mul (f W) 10000 (v W)) (hf : ab (f W) ≤ 298 / 100)
    {d : Rat} (hd : gameDepth all (f C) (f E) (f W) y d) : NoCaves (npOf v (trunc d)) := by
  have H : (256 : Rat) ≤ (height y : Int) := Rat.intCast_le_intCast.2 (high_up h0 h)
  obtain ⟨t, ht, hd⟩ := hd
  obtain ⟨g, g1, g2, g3, g4⟩ := gameLand_off (Rat.le_trans hf (by decide +kernel)) ht
  have V := near_of_exact hv (by rw [ab_mul, show ab (10000 : Rat) = 10000 by decide]; grind)
  have k : u * ab (f W * 10000) + speck ≤ 1 / 100 := by
    rw [ab_mul, show ab (10000 : Rat) = 10000 by decide]
    exact Rat.le_trans (Rat.add_le_add_right.2 (Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_right hf (by decide)) u0)) (by decide +kernel)
  have V := ab_le.1 (Rat.le_trans V k)
  have fw := ab_le.1 hf
  have ne : knotsOf 0 ≠ [] := by decide +kernel
  have most : -2801 / 1000 ≤ landX (f C) (f E) g ∧ landX (f C) (f E) g ≤ 1501 / 1000 := smooth_range ne fun p hp => by
    have := numbers_ok.1 p hp; exact erosion_most this.1 this.2 g2 (Rat.le_of_lt g3)
  have G := ab_le.1 (gameSum_off g4 (by rw [ab_le]; constructor <;> grind) hd)
  unfold depthX at G
  have k3 : 10000 * (390 * u) ≤ 1 := by decide +kernel
  have down : ∀ n : Int, d ≤ (n : Rat) → trunc d ≤ n := fun n h => by have := trunc_mono h; rwa [trunc_int] at this
  have t0 := down (-2) (by show d ≤ -2; grind)
  refine ⟨t0, fun h => down (-10000) ?_, ?_⟩
  · -- the ridges are low where weirdness is over 1.25
    have w : 5 / 4 ≤ ab (f W) := by
      rcases h with h | h
      · have : (12501 : Int) ≤ trunc (v W) := by rw [npOf_place v _ (by decide : W < 5)] at h; omega
        have := (trunc_ge_pos (by decide)).1 this
        have : (12501 : Rat) ≤ v W := this
        have := le_ab (f W); grind
      · have : ¬ -12500 ≤ trunc (v W) := by rw [npOf_place v _ (by decide : W < 5)] at h; omega
        have := mt (trunc_ge_nonpos (x := v W) (e := -12500) (by decide)).2 this
        have : v W ≤ -12500 - 1 := Rat.not_lt.1 this
        have := neg_le_ab (f W); grind
    have cn := crest_near
    have un : u ≤ 1 / 100000 := by decide +kernel
    have r := ab_le.1 g1
    rw [← ridgesX_ab, ridgesX_high (by grind)] at r
    have := (valley (c := f C) (e := f E) g2 (by grind)).2
    show d ≤ -10000
    grind
  · rw [npOf_place v _ (by decide : W < 5)]
    have a := trunc_mono (show ((-32000 : Int) : Rat) ≤ v W by show (-32000 : Rat) ≤ v W; grind)
    have b := trunc_mono (show v W ≤ ((32000 : Int) : Rat) by show v W ≤ (32000 : Rat); grind)
    rw [trunc_int] at a b
    exact ⟨a, b⟩

end MeasureProof
