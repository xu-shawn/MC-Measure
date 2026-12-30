import MeasureProof.Field
import MeasureProof.Interp

/-! # How much a noise bends

For three places in a row, `r` apart, `field_bend_x` and `field_bend_z` say how far the one in the middle can be from the middle between the other two:
`g0 - 2 g1 + g2` is at most `20 r^2`. The coefficients that `fit_nodes` finds are small for that reason, and so is what rounding does to them. -/

namespace MeasureProof

/-- the most that a noise bends in one direction: the slopes of the slopes of the weights around a place -/
def Pe.bendP : List Pe :=
  let a := Pe.fade1P .x; let b := Pe.fade2P; let two := Pe.num 2 0 1
  [(two.mul a).add (Pe.x.mul b), (two.mul a).add ((Pe.x.sub Pe.one).mul b), b, b]
theorem bend_check : Pe.small 64 64 20 1 14 6 0 Pe.bendP = true := by decide +kernel

theorem bend_lines {t : Rat} (h0 : 0 ≤ t) (h1 : t ≤ 1) : ab (2 * fade1 t + t * fade2 t) + (ab (2 * fade1 t + (t - 1) * fade2 t) + (ab (fade2 t) + ab (fade2 t))) ≤ 20 := by
  have e64 : ((2 ^ 6 : Nat) : Rat) = 64 := rfl
  have e20 : ((20 : Nat) : Rat) / (1 : Nat) = 20 := by decide +kernel
  have e1 : ((2 ^ 0 : Nat) : Rat) = 1 := rfl
  have h := Pe.small_spec bend_check (x := t) (y := 0) h0 (by rw [e64]; grind) Rat.le_refl (by rw [e1]; grind)
  rw [e20] at h
  have e2 : ((2 : Nat) : Rat) = 2 := rfl
  simp only [Pe.bendP, Pe.total, Pe.val, Pe.val_fade1, Pe.val_fade2, Pe.val_one, Rat.add_zero] at h
  rw [show (((2 : Nat) : Rat) - (0 : Nat)) / (1 : Nat) = 2 by decide +kernel] at h
  exact h

/-- a noise along a line, by the lattice lines across it -/
def onLine (n : Nat) (p q : Nat → Rat) (v : Rat) : Rat := sum n fun i => p i * wt (v - i) + q i * xt (v - i)

/-- the slope of the slope -/
def bend (n : Nat) (p q : Nat → Rat) (v : Rat) : Rat := sum n fun i => p i * wt2 (v - i) + q i * xt2 (v - i)

theorem bend_le {n : Nat} {p q : Nat → Rat} (hn : 2 ≤ n) (hp : ∀ i < n, ab (p i) ≤ 1) (hq : ∀ i < n, ab (q i) ≤ 1) {v : Rat} (v0 : 0 ≤ v) (v1 : v ≤ (n : Rat) - 1) : ab (bend n p q v) ≤ 20 := by
  obtain ⟨i, i1, i2, i3⟩ := cell_of hn v0 v1
  have a := line_near i2 i3
  unfold bend
  rw [sum_two i1 fun k _ h1 h2 => by have h := line_far i2 i3 h1 h2; rw [h.2.2.1, h.2.2.2.2.2]; grind]
  unfold xt2
  have e : v - ((i + 1 : Nat) : Rat) = v - i - 1 := by push_cast; grind
  have b := bend_lines (t := v - i) (by grind) (by grind)
  have p0 := hp i (by omega); have p1 := hp (i + 1) i1; have q0 := hq i (by omega); have q1 := hq (i + 1) i1
  rw [a.2.1, a.2.2.1, a.2.2.2.2.1, a.2.2.2.2.2, e]
  generalize v - i = t at *; generalize fade1 t = f at *; generalize fade2 t = g at *
  have t1 := ab_mul_le p0 (show ab (-g) ≤ ab g by rw [ab_neg]; exact Rat.le_refl)
  have t2 := ab_mul_le p1 (Rat.le_refl (a := ab g))
  have t3 := ab_mul_le q0 (show ab (2 * -f + t * -g) ≤ ab (2 * f + t * g) by rw [show 2 * -f + t * -g = -(2 * f + t * g) by grind, ab_neg]; exact Rat.le_refl)
  have t4 := ab_mul_le q1 (Rat.le_refl (a := ab (2 * f + (t - 1) * g)))
  have s1 := ab_add (p i * -g + q i * (2 * -f + t * -g)) (p (i + 1) * g + q (i + 1) * (2 * f + (t - 1) * g))
  have s2 := ab_add (p i * -g) (q i * (2 * -f + t * -g)); have s3 := ab_add (p (i + 1) * g) (q (i + 1) * (2 * f + (t - 1) * g))
  grind

/-- **Three places in a row** on a line -/
theorem line_bend {n : Nat} {p q : Nat → Rat} (hn : 2 ≤ n) (hp : ∀ i < n, ab (p i) ≤ 1) (hq : ∀ i < n, ab (q i) ≤ 1) {v r : Rat} (r0 : 0 ≤ r) (v0 : 0 ≤ v - r) (v1 : v + r ≤ (n : Rat) - 1) :
    ab (onLine n p q (v - r) - 2 * onLine n p q v + onLine n p q (v + r)) ≤ 20 * (r * r) := by
  -- one direction of it, for the noise and for minus the noise
  have half : ∀ {p q : Nat → Rat}, (∀ i < n, ab (p i) ≤ 1) → (∀ i < n, ab (q i) ≤ 1) → 2 * onLine n p q v - onLine n p q (v - r) - onLine n p q (v + r) ≤ 20 * (r * r) := by
    intro p q hp hq
    rcases (by grind : r = 0 ∨ 0 < r) with h | h
    · rw [h, show v - 0 = v by grind, Rat.add_zero]; grind
    have hr : v - r ≤ v + r := by grind
    generalize hc : (onLine n p q (v + r) - onLine n p q (v - r)) / (2 * r) = c
    have hc : c * (2 * r) = onLine n p q (v + r) - onLine n p q (v - r) := by rw [← hc]; exact Rat.div_mul_cancel (by grind)
    have s1 : Slope (v - r) (v + r) (onLine n p q) fun t => sum n fun i => p i * wt1 (t - i) + q i * xt1 (t - i) := by
      unfold onLine
      exact Slope.sum n fun i _ => ((Slope.move (fun h => wt_slope h) (-(i : Rat)) hr).smul (p i) hr |>.add ((Slope.move (fun h => xt_slope h) (-(i : Rat)) hr).smul (q i) hr)).congr
        (fun t _ _ => by rw [show t + -(i : Rat) = t - i by grind]) fun t _ _ => by rw [show t + -(i : Rat) = t - i by grind]
    have s2 : Slope (v - r) (v + r) (fun t => sum n fun i => p i * wt1 (t - i) + q i * xt1 (t - i)) (bend n p q) := by
      unfold bend
      exact Slope.sum n fun i _ => ((Slope.move (fun h => wt1_slope h) (-(i : Rat)) hr).smul (p i) hr |>.add ((Slope.move (fun h => xt1_slope h) (-(i : Rat)) hr).smul (q i) hr)).congr
        (fun t _ _ => by rw [show t + -(i : Rat) = t - i by grind]) fun t _ _ => by rw [show t + -(i : Rat) = t - i by grind]
    have t1 := s1.sub ((Slope.id (a := v - r) (b := v + r)).smul c hr) hr
    have t2 := s2.sub (Slope.const (a := v - r) (b := v + r) (c * 1)) hr
    have b := below_ends t1 t2 (K := 20) (m := onLine n p q (v - r) - c * (v - r)) (x := v) (fun t h1 h2 => by have := (ab_le.1 (bend_le hn hp hq (v := t) (by grind) (by grind))).1; grind)
      Rat.le_refl (by grind) (by decide +kernel) (by grind) (by grind)
    grind
  have h1 := half hp hq
  have h2 := half (p := fun i => -p i) (q := fun i => -q i) (fun i hi => by rw [ab_neg]; exact hp i hi) (fun i hi => by rw [ab_neg]; exact hq i hi)
  have e : ∀ t, onLine n (fun i => -p i) (fun i => -q i) t = -onLine n p q t := by
    intro t; unfold onLine; rw [show -(sum n fun i => p i * wt (t - i) + q i * xt (t - i)) = -1 * (sum n fun i => p i * wt (t - i) + q i * xt (t - i)) by grind, ← sum_mul]
    exact sum_congr fun i _ => by grind
  rw [e, e, e] at h2
  rw [ab_le]; constructor <;> grind

/-! ## On a plane -/

/-- the weights of all lattice lines -/
theorem weights_sum {m : Nat} {w : Rat} (hm : 2 ≤ m) (w0 : 0 ≤ w) (w1 : w ≤ (m : Rat) - 1) :
    (sum m fun j => ab (wt (w - j))) ≤ 1 ∧ (sum m fun j => ab (xt (w - j))) ≤ 1 / 2 := by
  obtain ⟨j, j1, j2, j3⟩ := cell_of hm w0 w1
  have a := line_near j2 j3
  have e : w - ((j + 1 : Nat) : Rat) = w - j - 1 := by push_cast; grind
  have f0 := fade_nonneg (show 0 ≤ w - j by grind); have f1 := fade_le (show w - j ≤ 1 by grind)
  constructor
  · rw [sum_two j1 fun k _ h1 h2 => by have h := line_far j2 j3 h1 h2; rw [h.1, ab_zero], a.1, a.2.2.2.1, ab_of_nonneg f0, ab_of_nonneg (by grind)]; grind
  · rw [sum_two j1 fun k _ h1 h2 => by have h := line_far j2 j3 h1 h2; rw [h.2.2.2.1, ab_zero]]
    unfold xt
    rw [a.1, a.2.2.2.1, e]
    have b := mid_half (show 0 ≤ w - j by grind) (show w - j ≤ 1 by grind)
    unfold mid lerp at b
    generalize w - j = t at *; generalize fade t = f at *
    rw [ab_of_nonneg (Rat.mul_nonneg (by grind) (by grind)), show (t - 1) * f = -((1 - t) * f) by grind, ab_neg, ab_of_nonneg (Rat.mul_nonneg (by grind) (by grind))]
    grind

/-- what the lattice lines across the first direction have -/
def crossW (m : Nat) (b c : Nat → Nat → Rat) (w : Rat) (i : Nat) : Rat := sum m fun j => b i j * xt (w - j) + c i j * wt (w - j)
def crossX (m : Nat) (a : Nat → Nat → Rat) (w : Rat) (i : Nat) : Rat := sum m fun j => a i j * wt (w - j)

theorem plane_line (n m : Nat) (a b c : Nat → Nat → Rat) (v w : Rat) : plane n m a b c v w = onLine n (crossW m b c w) (crossX m a w) v := by
  unfold plane onLine crossW crossX
  refine sum_congr fun i _ => ?_
  rw [← sum_mul_right, ← sum_mul_right, ← sum_add]
  exact sum_congr fun j _ => by grind

theorem cross_le {m : Nat} {a b c : Nat → Nat → Rat} (hf : Fair a b c) {w : Rat} (hm : 2 ≤ m) (w0 : 0 ≤ w) (w1 : w ≤ (m : Rat) - 1) (i : Nat) : ab (crossW m b c w i) ≤ 1 ∧ ab (crossX m a w i) ≤ 1 := by
  have s := weights_sum hm w0 w1
  constructor
  · unfold crossW
    refine Rat.le_trans (ab_sum _ _) (Rat.le_trans (sum_le (g := fun j => ab (xt (w - j)) + 1 / 2 * ab (wt (w - j))) fun j _ => ?_) ?_)
    · have := ab_add (b i j * xt (w - j)) (c i j * wt (w - j))
      have := ab_mul_le (hf.b i j) (Rat.le_refl (a := ab (xt (w - j)))); have := ab_mul_le (hf.c i j) (Rat.le_refl (a := ab (wt (w - j)))); grind
    · rw [sum_add, sum_mul]; grind
  · unfold crossX
    refine Rat.le_trans (ab_sum _ _) (Rat.le_trans (sum_le (g := fun j => ab (wt (w - j))) fun j _ => ?_) s.1)
    have := ab_mul_le (hf.a i j) (Rat.le_refl (a := ab (wt (w - j)))); grind

/-- the same with the directions swapped -/
theorem plane_swap (n m : Nat) (a b c : Nat → Nat → Rat) (v w : Rat) : plane n m a b c v w = plane m n (fun i j => b j i) (fun i j => a j i) (fun i j => c j i) w v := by
  unfold plane
  rw [sum_comm]
  exact sum_congr fun j _ => sum_congr fun i _ => by grind
theorem Fair.swap {a b c : Nat → Nat → Rat} (h : Fair a b c) : Fair (fun i j => b j i) (fun i j => a j i) fun i j => c j i := ⟨fun i j => h.b j i, fun i j => h.a j i, fun i j => h.c j i⟩

theorem plane_bend {n m : Nat} {a b c : Nat → Nat → Rat} (hf : Fair a b c) {v w r : Rat} (hn : 2 ≤ n) (hm : 2 ≤ m) (r0 : 0 ≤ r) (v0 : 0 ≤ v - r) (v1 : v + r ≤ (n : Rat) - 1) (w0 : 0 ≤ w)
    (w1 : w ≤ (m : Rat) - 1) : ab (plane n m a b c (v - r) w - 2 * plane n m a b c v w + plane n m a b c (v + r) w) ≤ 20 * (r * r) := by
  rw [plane_line, plane_line, plane_line]
  exact line_bend hn (fun i _ => (cross_le hf hm w0 w1 i).1) (fun i _ => (cross_le hf hm w0 w1 i).2) r0 v0 v1

/-! ## A part of the lattice -/

/-- the 4 x 4 lattice points around lattice cell `i k` -/
def around (G : Field) (Y : Rat) (i k : Int) (p q : Nat) : Flat := planeOf G Y.floor (Y - Y.floor) (i - 1) (k - 1) p q
def Field.near (G : Field) (Y : Rat) (i k : Int) (v w : Rat) : Rat := plane 4 4 (fun p q => (around G Y i k p q).a) (fun p q => (around G Y i k p q).b) (fun p q => (around G Y i k p q).c) v w

theorem fair_around {G : Field} (hG : G.Two) (Y : Rat) (i k : Int) : Fair (fun p q => (around G Y i k p q).a) (fun p q => (around G Y i k p q).b) fun p q => (around G Y i k p q).c := by
  have y := frac_le Y; exact fair_plane hG _ y.1 y.2 _ _

/-- the noise near a lattice cell is the one of that plane -/
theorem field_near (G : Field) (Y : Rat) {i k : Int} {X Z : Rat} (x0 : 0 ≤ X - i + 1) (x1 : X - i + 1 ≤ 3) (z0 : 0 ≤ Z - k + 1) (z1 : Z - k + 1 ≤ 3) :
    G.at X Y Z = G.near Y i k (X - i + 1) (Z - k + 1) := by
  have cell : ∀ {i : Int} {X : Rat}, 0 ≤ X - i + 1 → X - i + 1 ≤ 3 → ∃ p : Nat, p + 1 < 4 ∧ ((i - 1 + p : Int) : Rat) ≤ X ∧ X ≤ ((i - 1 + p : Int) : Rat) + 1 := by
    intro i X h0 h1
    obtain ⟨p, p1, p2, p3⟩ := cell_of (n := 4) (u := X - i + 1) (by omega) h0 (by rw [show ((4 : Nat) : Rat) = 4 from rfl]; grind)
    exact ⟨p, p1, by push_cast; grind, by push_cast; grind⟩
  obtain ⟨p, p1, p2, p3⟩ := cell x0 x1; obtain ⟨q, q1, q2, q3⟩ := cell z0 z1
  rw [← field_cell G p2 p3 q2 q3, noise_plane G Y.floor (Y - Y.floor) p1 q1 p2 p3 q2 q3]
  unfold Field.near around
  rw [show X - ((i - 1 : Int) : Rat) = X - i + 1 by push_cast; grind, show Z - ((k - 1 : Int) : Rat) = Z - k + 1 by push_cast; grind]

/-- **How much a noise bends**, along x and along z -/
theorem field_bend_x {G : Field} (hG : G.Two) {X Y Z r : Rat} (r0 : 0 ≤ r) (r1 : r ≤ 1) :
    ab (G.at (X - r) Y Z - 2 * G.at X Y Z + G.at (X + r) Y Z) ≤ 20 * (r * r) := by
  have fx := floor_spec X; have fz := floor_spec Z
  have e4 : ((4 : Nat) : Rat) = 4 := rfl
  rw [field_near G Y (i := X.floor) (k := Z.floor) (X := X - r) (Z := Z) (by grind) (by grind) (by grind) (by grind),
    field_near G Y (i := X.floor) (k := Z.floor) (X := X) (Z := Z) (by grind) (by grind) (by grind) (by grind),
    field_near G Y (i := X.floor) (k := Z.floor) (X := X + r) (Z := Z) (by grind) (by grind) (by grind) (by grind)]
  unfold Field.near
  rw [show X - r - X.floor + 1 = X - X.floor + 1 - r by grind, show X + r - X.floor + 1 = X - X.floor + 1 + r by grind]
  exact plane_bend (fair_around hG Y _ _) (by omega) (by omega) r0 (by grind) (by rw [e4]; grind) (by grind) (by rw [e4]; grind)

theorem field_bend_z {G : Field} (hG : G.Two) {X Y Z r : Rat} (r0 : 0 ≤ r) (r1 : r ≤ 1) :
    ab (G.at X Y (Z - r) - 2 * G.at X Y Z + G.at X Y (Z + r)) ≤ 20 * (r * r) := by
  have fx := floor_spec X; have fz := floor_spec Z
  have e4 : ((4 : Nat) : Rat) = 4 := rfl
  rw [field_near G Y (i := X.floor) (k := Z.floor) (X := X) (Z := Z - r) (by grind) (by grind) (by grind) (by grind),
    field_near G Y (i := X.floor) (k := Z.floor) (X := X) (Z := Z) (by grind) (by grind) (by grind) (by grind),
    field_near G Y (i := X.floor) (k := Z.floor) (X := X) (Z := Z + r) (by grind) (by grind) (by grind) (by grind)]
  unfold Field.near
  rw [plane_swap, plane_swap _ _ _ _ _ _ (Z - Z.floor + 1), plane_swap _ _ _ _ _ _ (Z + r - Z.floor + 1), show Z - r - Z.floor + 1 = Z - Z.floor + 1 - r by grind,
    show Z + r - Z.floor + 1 = Z - Z.floor + 1 + r by grind]
  exact plane_bend (fair_around hG Y _ _).swap (by omega) (by omega) r0 (by grind) (by rw [e4]; grind) (by grind) (by rw [e4]; grind)

end MeasureProof
