import MeasureProof.Steep

/-! # A noise on a plane

`plane` is the noise at a fixed height, for a part of the lattice that starts at some lattice point and has `n` by `m` of them. `a`, `b` and `c` are
what `planes` in fast.c calculates.

`plane_slope`: when it moves by at most `r` in both directions, a noise of amplitude 1 changes by at most `6.5 r`. -/

namespace MeasureProof

def plane (n m : Nat) (a b c : Nat → Nat → Rat) (u w : Rat) : Rat :=
  sum n fun i => sum m fun j => a i j * (xt (u - i) * wt (w - j)) + b i j * (wt (u - i) * xt (w - j)) + c i j * (wt (u - i) * wt (w - j))

/-- what the gradients allow -/
structure Fair (a b c : Nat → Nat → Rat) : Prop where
  a : ∀ i j, ab (a i j) ≤ 1
  b : ∀ i j, ab (b i j) ≤ 1
  c : ∀ i j, ab (c i j) ≤ 1 / 2

/-! ## Only two lattice lines matter -/

theorem sum_two {n i : Nat} {f : Nat → Rat} (hi : i + 1 < n) (h : ∀ k < n, k ≠ i → k ≠ i + 1 → f k = 0) : sum n f = f i + f (i + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = i + 2 + k := ⟨n - (i + 2), by omega⟩
  rw [sum_split, sum_congr (g := fun _ => 0) (n := k) fun j hj => h _ (by omega) (by omega) (by omega), sum_zero]
  have e : sum (i + 2) f = sum i f + f i + f (i + 1) := rfl
  rw [e, sum_congr (g := fun _ => 0) (n := i) fun j hj => h _ (by omega) (by omega) (by omega), sum_zero]
  grind

/-- the lattice cell that a place is in -/
theorem cell_of {n : Nat} {u : Rat} (hn : 2 ≤ n) (h0 : 0 ≤ u) (h1 : u ≤ (n : Rat) - 1) : ∃ i : Nat, i + 1 < n ∧ (i : Rat) ≤ u ∧ u ≤ i + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  induction k with
  | zero => exact ⟨0, by omega, h0, by have e : ((0 + 2 : Nat) : Rat) = 2 := rfl
                                       have e' : ((0 : Nat) : Rat) = 0 := rfl
                                       rw [e] at h1; rw [e']; grind⟩
  | succ k ih =>
    have e : ((k + 1 + 2 : Nat) : Rat) = k + 3 := by push_cast; grind
    have e' : ((k + 2 : Nat) : Rat) = k + 2 := by push_cast; grind
    have e'' : ((k + 1 : Nat) : Rat) = k + 1 := by push_cast; grind
    rcases Rat.le_total (a := u) (b := (k : Rat) + 1) with h | h
    · obtain ⟨i, h2, h3⟩ := ih (by omega) (by rw [e']; grind)
      exact ⟨i, by omega, h3⟩
    · exact ⟨k + 1, by omega, by rw [e'']; exact h, by rw [e'']; rw [e] at h1; grind⟩

/-- everything about a lattice line that is not next to `u` is 0 -/
theorem line_far {i k : Nat} {u : Rat} (h0 : (i : Rat) ≤ u) (h1 : u ≤ i + 1) (h2 : k ≠ i) (h3 : k ≠ i + 1) :
    wt (u - k) = 0 ∧ wt1 (u - k) = 0 ∧ wt2 (u - k) = 0 ∧ xt (u - k) = 0 ∧ xt1 (u - k) = 0 ∧ xt2 (u - k) = 0 := by
  have h : wt (u - k) = 0 ∧ wt1 (u - k) = 0 ∧ wt2 (u - k) = 0 := by
    rcases Nat.lt_or_gt_of_ne h2 with h | h
    · have : ((k + 1 : Nat) : Rat) ≤ i := by exact_mod_cast h
      have e : ((k + 1 : Nat) : Rat) = k + 1 := by push_cast; rfl
      exact wt_high (by grind)
    · have : ((i + 2 : Nat) : Rat) ≤ k := by exact_mod_cast (by omega : i + 2 ≤ k)
      have e : ((i + 2 : Nat) : Rat) = i + 2 := by push_cast; rfl
      exact wt_low (by grind)
  refine ⟨h.1, h.2.1, h.2.2, ?_, ?_, ?_⟩
  · unfold xt; rw [h.1]; grind
  · unfold xt1; rw [h.1, h.2.1]; grind
  · unfold xt2; rw [h.2.1, h.2.2]; grind

/-- the two that are next to it, from the place `x` in the lattice cell -/
theorem line_near {i : Nat} {u : Rat} (h0 : (i : Rat) ≤ u) (h1 : u ≤ i + 1) :
    wt (u - i) = 1 - fade (u - i) ∧ wt1 (u - i) = -fade1 (u - i) ∧ wt2 (u - i) = -fade2 (u - i) ∧
    wt (u - (i + 1 : Nat)) = fade (u - i) ∧ wt1 (u - (i + 1 : Nat)) = fade1 (u - i) ∧ wt2 (u - (i + 1 : Nat)) = fade2 (u - i) := by
  have e : u - ((i + 1 : Nat) : Rat) = u - i - 1 := by push_cast; grind
  rw [e]
  have a := wt_after (v := u - i) (by grind) (by grind)
  have b := wt_before (v := u - i - 1) (by grind) (by grind)
  rw [show 1 + (u - i - 1) = u - i by grind] at b
  refine ⟨by rw [a.1, fade_refl], ?_, ?_, b.1, b.2.1, b.2.2⟩
  · rw [a.2.1]; unfold fade1; grind
  · rw [a.2.2]; unfold fade2; grind

/-! ## The slope -/

/-- the slope of one lattice point's part, for moving by `p` and `q` -/
def part1 (a b c p q u w : Rat) : Rat :=
  a * (xt1 u * p * wt w + xt u * (wt1 w * q)) + b * (wt1 u * p * xt w + wt u * (xt1 w * q)) + c * (wt1 u * p * wt w + wt u * (wt1 w * q))
def plane1 (n m : Nat) (a b c : Nat → Nat → Rat) (p q u w : Rat) : Rat := sum n fun i => sum m fun j => part1 (a i j) (b i j) (c i j) p q (u - i) (w - j)

theorem part1_le {a b c s u w : Rat} (ha : ab a ≤ 1) (hb : ab b ≤ 1) (hc : ab c ≤ 1 / 2) :
    ab (part1 a b c 1 s u w) ≤ ab (xt1 u * wt w + s * (xt u * wt1 w)) + (ab (wt1 u * xt w + s * (wt u * xt1 w)) + ab (1 / 2 * (wt1 u * wt w + s * (wt u * wt1 w)))) := by
  have t1 := ab_mul_le ha (Rat.le_refl (a := ab (xt1 u * wt w + s * (xt u * wt1 w))))
  have t2 := ab_mul_le hb (Rat.le_refl (a := ab (wt1 u * xt w + s * (wt u * xt1 w))))
  have t3 := ab_mul_le hc (Rat.le_refl (a := ab (wt1 u * wt w + s * (wt u * wt1 w))))
  have e : ab (1 / 2 * (wt1 u * wt w + s * (wt u * wt1 w))) = 1 / 2 * ab (wt1 u * wt w + s * (wt u * wt1 w)) := ab_mul_nonneg (by grind)
  rw [e]
  have s1 := ab_add (a * (xt1 u * wt w + s * (xt u * wt1 w)) + b * (wt1 u * xt w + s * (wt u * xt1 w))) (c * (wt1 u * wt w + s * (wt u * wt1 w)))
  have s2 := ab_add (a * (xt1 u * wt w + s * (xt u * wt1 w))) (b * (wt1 u * xt w + s * (wt u * xt1 w)))
  rw [show part1 a b c 1 s u w = a * (xt1 u * wt w + s * (xt u * wt1 w)) + b * (wt1 u * xt w + s * (wt u * xt1 w)) + c * (wt1 u * wt w + s * (wt u * wt1 w)) by unfold part1; grind]
  grind

/-- the slope when it moves by the same in both directions, or by the same in opposite ones -/
theorem plane1_diag {n m : Nat} {a b c : Nat → Nat → Rat} (hf : Fair a b c) {u w : Rat} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (u0 : 0 ≤ u) (u1 : u ≤ (n : Rat) - 1) (w0 : 0 ≤ w) (w1 : w ≤ (m : Rat) - 1) {s : Rat} {sp : Pe} (hs : ∀ x y, sp.val x y = s)
    (hc : Pe.small 64 64 13 2 14 6 6 (Pe.slopeP sp) = true) : ab (plane1 n m a b c 1 s u w) ≤ 13 / 2 := by
  obtain ⟨i, i1, i2, i3⟩ := cell_of hn u0 u1
  obtain ⟨j, j1, j2, j3⟩ := cell_of hm w0 w1
  have hz : plane1 n m a b c 1 s u w =
      (part1 (a i j) (b i j) (c i j) 1 s (u - i) (w - j) + part1 (a i (j + 1)) (b i (j + 1)) (c i (j + 1)) 1 s (u - i) (w - (j + 1 : Nat))) +
      (part1 (a (i + 1) j) (b (i + 1) j) (c (i + 1) j) 1 s (u - (i + 1 : Nat)) (w - j) +
       part1 (a (i + 1) (j + 1)) (b (i + 1) (j + 1)) (c (i + 1) (j + 1)) 1 s (u - (i + 1 : Nat)) (w - (j + 1 : Nat))) := by
    unfold plane1
    rw [sum_two i1 fun k _ h1 h2 => ?_, sum_two j1 fun k _ h1 h2 => ?_, sum_two j1 fun k _ h1 h2 => ?_]
    · have f := line_far j2 j3 h1 h2; unfold part1; rw [f.1, f.2.1, f.2.2.2.1, f.2.2.2.2.1]; grind
    · have f := line_far j2 j3 h1 h2; unfold part1; rw [f.1, f.2.1, f.2.2.2.1, f.2.2.2.2.1]; grind
    · have f := line_far i2 i3 h1 h2
      rw [sum_congr (g := fun _ => 0) fun l _ => by unfold part1; rw [f.1, f.2.1, f.2.2.2.1, f.2.2.2.2.1]; grind, sum_zero]
  have nx := line_near i2 i3; have ny := line_near j2 j3
  have ex : u - ((i + 1 : Nat) : Rat) = u - i - 1 := by push_cast; grind
  have ey : w - ((j + 1 : Nat) : Rat) = w - j - 1 := by push_cast; grind
  have e64 : ((2 ^ 6 : Nat) : Rat) = 64 := rfl
  have h := Pe.small_spec hc (x := u - i) (y := w - j) (by grind) (by rw [e64]; grind) (by grind) (by rw [e64]; grind)
  have e13 : ((13 : Nat) : Rat) / (2 : Nat) = 13 / 2 := rfl
  rw [e13] at h
  refine Rat.le_trans ?_ h
  rw [hz]
  have t := ab_add (part1 (a i j) (b i j) (c i j) 1 s (u - i) (w - j) + part1 (a i (j + 1)) (b i (j + 1)) (c i (j + 1)) 1 s (u - i) (w - (j + 1 : Nat)))
    (part1 (a (i + 1) j) (b (i + 1) j) (c (i + 1) j) 1 s (u - (i + 1 : Nat)) (w - j) + part1 (a (i + 1) (j + 1)) (b (i + 1) (j + 1)) (c (i + 1) (j + 1)) 1 s (u - (i + 1 : Nat)) (w - (j + 1 : Nat)))
  have t' := ab_add (part1 (a i j) (b i j) (c i j) 1 s (u - i) (w - j)) (part1 (a i (j + 1)) (b i (j + 1)) (c i (j + 1)) 1 s (u - i) (w - (j + 1 : Nat)))
  have t'' := ab_add (part1 (a (i + 1) j) (b (i + 1) j) (c (i + 1) j) 1 s (u - (i + 1 : Nat)) (w - j)) (part1 (a (i + 1) (j + 1)) (b (i + 1) (j + 1)) (c (i + 1) (j + 1)) 1 s (u - (i + 1 : Nat)) (w - (j + 1 : Nat)))
  have p1 := part1_le (s := s) (u := u - i) (w := w - j) (hf.a i j) (hf.b i j) (hf.c i j)
  have p2 := part1_le (s := s) (u := u - i) (w := w - (j + 1 : Nat)) (hf.a i (j + 1)) (hf.b i (j + 1)) (hf.c i (j + 1))
  have p3 := part1_le (s := s) (u := u - (i + 1 : Nat)) (w := w - j) (hf.a (i + 1) j) (hf.b (i + 1) j) (hf.c (i + 1) j)
  have p4 := part1_le (s := s) (u := u - (i + 1 : Nat)) (w := w - (j + 1 : Nat)) (hf.a (i + 1) (j + 1)) (hf.b (i + 1) (j + 1)) (hf.c (i + 1) (j + 1))
  -- the list has just these
  simp only [Pe.slopeP, Pe.cornerP, Pe.lineP, List.cons_append, List.nil_append, Pe.total, Bool.false_eq_true, ite_false, ite_true, Pe.val,
    Pe.val_fade, Pe.val_fade1, Pe.val_one, Pe.val_half, hs]
  have z : (((0 : Nat) : Rat) - (0 : Nat)) / (1 : Nat) = 0 := by decide +kernel
  rw [z]
  unfold xt xt1 at p1 p2 p3 p4
  rw [nx.1, nx.2.1, ny.1, ny.2.1] at p1
  rw [nx.1, nx.2.1, ny.2.2.2.1, ny.2.2.2.2.1, ey] at p2
  rw [nx.2.2.2.1, nx.2.2.2.2.1, ny.1, ny.2.1, ex] at p3
  rw [nx.2.2.2.1, nx.2.2.2.2.1, ny.2.2.2.1, ny.2.2.2.2.1, ex, ey] at p4
  simp only [show ∀ t : Rat, 0 - t = -t from fun t => by grind, Rat.add_zero] at *
  grind

/-- **The slope for any direction** -/
theorem plane1_le {n m : Nat} {a b c : Nat → Nat → Rat} (hf : Fair a b c) {u w p q r : Rat} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (u0 : 0 ≤ u) (u1 : u ≤ (n : Rat) - 1) (w0 : 0 ≤ w) (w1 : w ≤ (m : Rat) - 1) (hp : ab p ≤ r) (hq : ab q ≤ r) : ab (plane1 n m a b c p q u w) ≤ 13 / 2 * r := by
  have h1 := plane1_diag hf hn hm u0 u1 w0 w1 (s := 1) Pe.val_one slope_same
  have h2 := plane1_diag hf hn hm u0 u1 w0 w1 (s := -1) (sp := .num 0 1 1) (fun x y => by show (((0 : Nat) : Rat) - (1 : Nat)) / (1 : Nat) = -1; decide +kernel) slope_opposite
  have e : plane1 n m a b c p q u w = (p + q) / 2 * plane1 n m a b c 1 1 u w + (p - q) / 2 * plane1 n m a b c 1 (-1) u w := by
    unfold plane1
    rw [← sum_mul, ← sum_mul, ← sum_add]
    refine sum_congr fun i _ => ?_
    rw [← sum_mul, ← sum_mul, ← sum_add]
    refine sum_congr fun j _ => ?_
    unfold part1; grind
  have t := ab_add ((p + q) / 2 * plane1 n m a b c 1 1 u w) ((p - q) / 2 * plane1 n m a b c 1 (-1) u w)
  have t1 := Rat.mul_le_mul_of_nonneg_left h1 (ab_nonneg ((p + q) / 2))
  have t2 := Rat.mul_le_mul_of_nonneg_left h2 (ab_nonneg ((p - q) / 2))
  rw [← ab_mul] at t1 t2
  have h3 : ab ((p + q) / 2) + ab ((p - q) / 2) ≤ r := by
    rw [ab_le] at hp hq
    unfold ab; split <;> split <;> grind
  rw [e]; grind

/-- **When a noise of amplitude 1 moves by at most `r` in both directions, it changes by at most `6.5 r`** -/
theorem plane_slope {n m : Nat} {a b c : Nat → Nat → Rat} (hf : Fair a b c) {u w u' w' r : Rat} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (u0 : 0 ≤ u) (u1 : u ≤ (n : Rat) - 1) (w0 : 0 ≤ w) (w1 : w ≤ (m : Rat) - 1) (u0' : 0 ≤ u') (u1' : u' ≤ (n : Rat) - 1) (w0' : 0 ≤ w') (w1' : w' ≤ (m : Rat) - 1)
    (hp : ab (u' - u) ≤ r) (hq : ab (w' - w) ≤ r) : ab (plane n m a b c u' w' - plane n m a b c u w) ≤ 13 / 2 * r := by
  have h01 : (0 : Rat) ≤ 1 := by grind
  have between : ∀ {x y t N : Rat}, 0 ≤ x → x ≤ N → 0 ≤ y → y ≤ N → 0 ≤ t → t ≤ 1 → 0 ≤ x + (y - x) * t ∧ x + (y - x) * t ≤ N := by
    intro x y t N h1 h2 h3 h4 h5 h6
    have a1 := Rat.mul_nonneg h5 h3; have a2 := Rat.mul_nonneg (show 0 ≤ 1 - t by grind) h1
    have a3 := Rat.mul_nonneg h5 (show 0 ≤ N - y by grind); have a4 := Rat.mul_nonneg (show 0 ≤ 1 - t by grind) (show 0 ≤ N - x by grind)
    constructor <;> grind
  -- the way from one place to the other
  have line : ∀ (f f' : Rat → Rat) (_ : ∀ {a b : Rat}, a ≤ b → Slope a b f f') (p d : Rat), Slope 0 1 (fun t => f (p + d * t)) fun t => d * f' (p + d * t) := by
    intro f f' hs p d
    have hd := ab_nonneg d; have d1 := le_ab d; have d2 := neg_le_ab d
    refine (hs (a := p - ab d) (b := p + ab d) (by grind)).affine fun t h1 h2 => ?_
    have h3 : ab (d * t) ≤ ab d * 1 := ab_mul_le Rat.le_refl (by rw [ab_of_nonneg h1]; exact h2)
    rw [ab_le] at h3; grind
  have sl : Slope 0 1 (fun t => plane n m a b c (u + (u' - u) * t) (w + (w' - w) * t)) fun t => plane1 n m a b c (u' - u) (w' - w) (u + (u' - u) * t) (w + (w' - w) * t) := by
    unfold plane plane1
    have sums : ∀ (n : Nat) (F F' : Nat → Rat → Rat), (∀ i, Slope 0 1 (F i) (F' i)) → Slope 0 1 (fun t => sum n fun i => F i t) fun t => sum n fun i => F' i t := by
      intro n F F' h
      induction n with
      | zero => exact Slope.const 0
      | succ n ih => exact ih.add (h n)
    refine sums _ _ _ fun i => sums _ _ _ fun j => ?_
    have e : ∀ (p d t : Rat) (k : Nat), p + d * t - (k : Rat) = (p - k) + d * t := fun p d t k => by grind
    have wu := line wt wt1 wt_slope (u - i) (u' - u); have xu := line xt xt1 xt_slope (u - i) (u' - u)
    have ww := line wt wt1 wt_slope (w - j) (w' - w); have xw := line xt xt1 xt_slope (w - j) (w' - w)
    refine Slope.congr ((((xu.mul ww h01).smul (a i j) h01).add ((wu.mul xw h01).smul (b i j) h01)).add ((wu.mul ww h01).smul (c i j) h01)) (fun t _ _ => ?_) fun t _ _ => ?_
    · simp only [e]
    · unfold part1; simp only [e]; grind
  have := sl.change (L := 13 / 2 * r) (fun t h1 h2 => ?_) h01
  · rw [show u + (u' - u) * 1 = u' by grind, show w + (w' - w) * 1 = w' by grind, show u + (u' - u) * 0 = u by grind, show w + (w' - w) * 0 = w by grind] at this
    grind
  · have b1 := between u0 u1 u0' u1' h1 h2; have b2 := between w0 w1 w0' w1' h1 h2
    exact plane1_le hf hn hm b1.1 b1.2 b2.1 b2.2 hp hq

end MeasureProof
