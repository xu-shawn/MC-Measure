import MeasureProof.Curves

/-! # The curves in the C code are right

All that Curves.lean asks for is checked here, for one curve after the other so that it doesn't need much memory. -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace MeasureProof

theorem upto_none {P : Nat → Prop} : ∀ k < 0, P k := fun _ h => absurd h (Nat.not_lt_zero _)
theorem upto_next {P : Nat → Prop} {n : Nat} (h : P n) (k : ∀ k < n, P k) : ∀ k < n + 1, P k := fun j hj => by
  rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h1 | h1
  · exact k j h1
  · rw [h1]; exact h

set_option maxHeartbeats 4000000 in
/-- they are never steeper than 7, and what `curve_range` finds is right up to 25 in 2^-24 -/
theorem curves_ok : ∀ k < 27, curveOk u 7 (15 * u) 4 k = true := by
  iterate 27 refine upto_next (by decide +kernel) ?_
  exact upto_none

/-- the splines of cubiomes are these curves, and the rounding in `getSplinef` changes at most 100 in 2^-24 -/
theorem owners_ok : (owners.all fun p => decide (p.1 < 27) && owned (100 * u) p) = true := by decide +kernel

end MeasureProof
