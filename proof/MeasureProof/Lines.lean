import MeasureProof.CellOff

/-! # Rounding with the factors of both directions

`add_shift` and `fit_nodes` in tile.c calculate the factors of the lattice lines for each row and each column first (`factors`), and then everything is a
sum of products. For a noise these are four products for every place, `lines_off` says how exact they are. -/

namespace MeasureProof

/-- `w0` to `w3` in `factors`: for the constant of a plane and its slope to here, for the lattice line before and after the place -/
structure Weights where
  v0 : Rat
  x0 : Rat
  v1 : Rat
  x1 : Rat

section
variable {m : Type → Type} [Monad m] (A : Arith m)

/-- `factors`, for one place -/
def factors (d : Rat) : m Weights := do
  let t ← FADE A d
  let v0 ← A.sub 1 t
  return ⟨v0, ← A.mul d v0, t, ← A.mul (← A.sub d 1) t⟩

/-- `P[l][k]` in `fit_nodes` and `p[i]` in `add_shift`: what a lattice line gives for a place along it, from the two lattice points next to it -/
def lineP (n0 n1 : Flat) (w : Weights) : m Rat := do
  A.add (← A.add (← A.add (← A.mul n0.c w.v0) (← A.mul n0.a w.x0)) (← A.mul n1.c w.v1)) (← A.mul n1.a w.x1)
/-- `Q[l][k]` and `r[i]`: the slope across the line -/
def lineQ (n0 n1 : Flat) (w : Weights) : m Rat := do A.add (← A.mul n0.b w.v0) (← A.mul n1.b w.v1)

/-- the products with the factors of the other direction -/
def fourProducts (n : Nat → Nat → Flat) (x z : Rat) : m (Rat × Rat × Rat × Rat) := do
  let w ← factors A x
  let h ← factors A z
  let p0 ← lineP A (n 0 0) (n 1 0) w
  let q0 ← lineQ A (n 0 0) (n 1 0) w
  let p1 ← lineP A (n 0 1) (n 1 1) w
  let q1 ← lineQ A (n 0 1) (n 1 1) w
  return (← A.mul p0 h.v0, ← A.mul q0 h.x0, ← A.mul p1 h.v1, ← A.mul q1 h.x1)
end

/-! ## The factors -/

/-- a factor `w` that should be `W`: `e` is from `FADE`, times `k` -/
structure Weight (w W k e : Rat) : Prop where
  k0 : 0 ≤ k
  k1 : k ≤ 1
  most : ab W ≤ 1
  off : ab (w - W) ≤ (e * k + 2 * ab W + 1 / 100) * u

theorem one_near {x r : Rat} (h : r = x ∨ Rounds x r) (hx : ab x ≤ 10) : ab (r - x) ≤ (ab x + 1 / 1000) * u := by
  have a := near_of_exact h (by grind)
  have : speck ≤ 1 / 1000 * u := by decide +kernel
  grind

theorem factors_off {d e : Rat} {w : Weights} (d0 : 0 ≤ d) (d1 : d ≤ 1) (h : factors all d w) (e0 : 0 ≤ e) (e1 : e ≤ 5) (he : ∀ r, FADE all d r → ab (r - fade d) ≤ e * u) :
    Weight w.v0 (1 - fade d) 1 e ∧ Weight w.x0 (d * (1 - fade d)) d e ∧ Weight w.v1 (fade d) 1 e ∧ Weight w.x1 ((d - 1) * fade d) (1 - d) e := by
  obtain ⟨t, h1, v0, h2, x0, h3, d', h4, x1, h5, rfl⟩ := h
  have ht := he t h1
  have f0 := fade_nonneg d0; have f1 := fade_le d1
  have U := u_pos
  have eu : e * u ≤ 1 / 100000 := by have := Rat.mul_le_mul_of_nonneg_right e1 (Rat.le_of_lt U); have : 5 * u ≤ 1 / 100000 := by decide +kernel
                                     grind
  dsimp only
  have ab1 : ab (1 - fade d) = 1 - fade d := ab_of_nonneg (by grind)
  have n0 : 0 ≤ 1 - fade d := by grind
  have small : 1 / 100000 * u + 1 / 1000 * u ≤ 1 / 500 * u := by decide +kernel
  -- 1 - t
  have a1 : ab (v0 - (1 - fade d)) ≤ (e + (1 - fade d) + 1 / 500) * u := by
    have b1 : ab (1 - t - (1 - fade d)) ≤ e * u := by rw [show 1 - t - (1 - fade d) = -(t - fade d) by grind, ab_neg]; exact ht
    have b2 := ab_add (1 - fade d) (1 - t - (1 - fade d)); rw [show 1 - fade d + (1 - t - (1 - fade d)) = 1 - t by grind, ab1] at b2
    have b3 := one_near (Or.inr h2) (by grind)
    have b4 := ab_via v0 (1 - t) (1 - fade d)
    have b5 := Rat.mul_le_mul_of_nonneg_right (show ab (1 - t) + 1 / 1000 ≤ 1 - fade d + 1 / 100000 + 1 / 1000 by grind) (Rat.le_of_lt U)
    grind
  have a2 : ab v0 ≤ 1 - fade d + 1 / 10000 := by
    have b2 := ab_add (1 - fade d) (v0 - (1 - fade d)); rw [show 1 - fade d + (v0 - (1 - fade d)) = v0 by grind, ab1] at b2
    have b3 := Rat.mul_le_mul_of_nonneg_right (show e + (1 - fade d) + 1 / 500 ≤ 7 by grind) (Rat.le_of_lt U)
    have : 7 * u ≤ 1 / 10000 := by decide +kernel
    grind
  have w0 : 0 ≤ d * (1 - fade d) := Rat.mul_nonneg d0 n0
  have w1 : d * (1 - fade d) ≤ 1 := by have := mul_le d0 (show (0 : Rat) ≤ 1 by decide +kernel) d1 (show 1 - fade d ≤ 1 by grind); grind
  -- d (1 - t)
  have a3 : ab (x0 - d * (1 - fade d)) ≤ (e * d + 2 * (d * (1 - fade d)) + 1 / 100) * u := by
    have b1 : ab (d * v0 - d * (1 - fade d)) ≤ d * ((e + (1 - fade d) + 1 / 500) * u) := by
      rw [show d * v0 - d * (1 - fade d) = d * (v0 - (1 - fade d)) by grind, ab_mul_nonneg d0]; exact Rat.mul_le_mul_of_nonneg_left a1 d0
    have b2 : ab (d * v0) ≤ d * (1 - fade d) + 1 / 10000 := by
      rw [ab_mul_nonneg d0]; have := Rat.mul_le_mul_of_nonneg_left a2 d0; have := Rat.mul_le_mul_of_nonneg_right d1 (show (0 : Rat) ≤ 1 / 10000 by decide +kernel); grind
    have b3 := one_near h3 (by grind)
    have b4 := ab_via x0 (d * v0) (d * (1 - fade d))
    have b5 := Rat.mul_le_mul_of_nonneg_right (show ab (d * v0) + 1 / 1000 ≤ d * (1 - fade d) + 1 / 10000 + 1 / 1000 by grind) (Rat.le_of_lt U)
    have b6 := Rat.mul_le_mul_of_nonneg_right d1 (show 0 ≤ 1 / 500 * u by decide +kernel)
    grind
  -- (d - 1) t
  have ad : ab (d - 1) = 1 - d := by rw [ab_of_nonpos (by grind)]; grind
  have g1 := one_near (Or.inr h4) (by rw [ad]; grind)
  rw [ad] at g1
  have g2 : (1 - d + 1 / 1000) * u ≤ 1 / 100000 := by
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (show 1 - d + 1 / 1000 ≤ 2 by grind) (Rat.le_of_lt U)) (by decide +kernel)
  have aT : ab t ≤ 2 := by
    have := ab_add (fade d) (t - fade d); rw [show fade d + (t - fade d) = t by grind, ab_of_nonneg f0] at this; grind
  have z0 := Rat.mul_nonneg (show 0 ≤ 1 - d by grind) f0
  have z1 : (1 - d) * fade d ≤ 1 := by have := mul_le (show 0 ≤ 1 - d by grind) (show (0 : Rat) ≤ 1 by decide +kernel) (show 1 - d ≤ 1 by grind) f1; grind
  have az : ab ((d - 1) * fade d) = (1 - d) * fade d := by rw [ab_mul, ad, ab_of_nonneg f0]
  have a4 : ab (x1 - (d - 1) * fade d) ≤ (e * (1 - d) + 2 * ((1 - d) * fade d) + 1 / 100) * u := by
    have c1 := ab_mul_le g1 (Rat.le_refl (a := ab (fade d))); rw [ab_of_nonneg f0] at c1
    have c2 := ab_mul_le (Rat.le_refl (a := ab (d - 1))) ht; rw [ad] at c2
    have c3 := ab_mul_le g1 ht
    have s1 := ab_add ((d' - (d - 1)) * fade d + (d - 1) * (t - fade d)) ((d' - (d - 1)) * (t - fade d)); have s2 := ab_add ((d' - (d - 1)) * fade d) ((d - 1) * (t - fade d))
    have c4 : (1 - d + 1 / 1000) * u * (e * u) ≤ 1 / 1000 * u := by
      have := mul_le (a := (1 - d + 1 / 1000) * u) (b := 2 * u) (c := e * u) (d := 1 / 100000) (Rat.mul_nonneg (by grind) (Rat.le_of_lt U)) (by decide +kernel) (Rat.mul_le_mul_of_nonneg_right (by grind) (Rat.le_of_lt U)) eu
      exact Rat.le_trans this (by decide +kernel)
    have c5 := Rat.mul_le_mul_of_nonneg_right f1 (show 0 ≤ 1 / 1000 * u by decide +kernel)
    have c6 : ab (d' * t - (d - 1) * fade d) ≤ (e * (1 - d) + (1 - d) * fade d + 1 / 500) * u := by
      rw [show d' * t - (d - 1) * fade d = (d' - (d - 1)) * fade d + (d - 1) * (t - fade d) + (d' - (d - 1)) * (t - fade d) by grind]; grind
    have c7 := ab_add ((d - 1) * fade d) (d' * t - (d - 1) * fade d); rw [show (d - 1) * fade d + (d' * t - (d - 1) * fade d) = d' * t by grind, az] at c7
    have c8 : (e * (1 - d) + (1 - d) * fade d + 1 / 500) * u ≤ 1 / 1000 := by
      have : e * (1 - d) ≤ 5 := by have := mul_le e0 (show (0 : Rat) ≤ 1 by decide +kernel) e1 (show 1 - d ≤ 1 by grind); grind
      exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (show _ ≤ (7 : Rat) by grind) (Rat.le_of_lt U)) (by decide +kernel)
    have c9 := one_near h5 (by grind)
    have c10 := Rat.mul_le_mul_of_nonneg_right (show ab (d' * t) + 1 / 1000 ≤ (1 - d) * fade d + 1 / 1000 + 1 / 1000 by grind) (Rat.le_of_lt U)
    have c11 := ab_via x1 (d' * t) ((d - 1) * fade d)
    grind
  refine ⟨⟨by decide +kernel, by decide +kernel, by grind, ?_⟩, ⟨d0, d1, by rw [ab_of_nonneg w0]; exact w1, by rw [ab_of_nonneg w0]; exact a3⟩,
    ⟨by decide +kernel, by decide +kernel, by rw [ab_of_nonneg f0]; exact f1, ?_⟩, ⟨by grind, by grind, by rw [az]; exact z1, by rw [az]; exact a4⟩⟩
  · rw [ab1]; exact Rat.le_trans a1 (Rat.mul_le_mul_of_nonneg_right (by grind) (Rat.le_of_lt U))
  · rw [ab_of_nonneg f0]; exact Rat.le_trans ht (Rat.mul_le_mul_of_nonneg_right (by grind) (Rat.le_of_lt U))

/-! ## The lines -/

/-- a value `x` with the scale `s` that should be `X`: at most `m`, and `a m + b` units off -/
theorem weight_term {s n N Nm a b w W k e p : Rat} (hs : Scale s) (hn : ab (n / s - N) ≤ (a * Nm + b) * u) (hN : ab N ≤ Nm) (N2 : Nm ≤ 2) (a0 : 0 ≤ a) (a1 : a ≤ 10) (b0 : 0 ≤ b) (b1 : b ≤ 30)
    (hw : Weight w W k e) (e0 : 0 ≤ e) (e1 : e ≤ 5) (hp : p = n * w ∨ Rounds (n * w) p) :
    ab (p / s - N * W) ≤ ((a + 3) * (Nm * ab W) + b * ab W + e * (k * Nm) + 1 / 40) * u ∧ ab (N * W) ≤ Nm * ab W := by
  have s0 := hs.pos
  have es : s * (n / s) = n := by have := Rat.div_mul_cancel (a := n) (b := s) (by grind); grind
  have W0 := ab_nonneg W; have W1 := hw.most; have N0 := Rat.le_trans (ab_nonneg N) hN
  have U := u_pos
  have nw : Nm * ab W ≤ 2 := by have := mul_le N0 (show (0 : Rat) ≤ 1 by decide +kernel) N2 W1; grind
  have nw0 := Rat.mul_nonneg N0 W0
  have ek : 0 ≤ e * k ∧ e * k ≤ 5 := ⟨Rat.mul_nonneg e0 hw.k0, by have := mul_le e0 (show (0 : Rat) ≤ 1 by decide +kernel) e1 hw.k1; grind⟩
  have t0 := ab_mul_le hN (Rat.le_refl (a := ab W))
  have t1 := ab_mul_le hN hw.off; have t2 := ab_mul_le hn (Rat.le_refl (a := ab W)); have t3 := ab_mul_le hn hw.off
  have aN : a * Nm ≤ 20 := by have := mul_le a0 (show (0 : Rat) ≤ 2 by decide +kernel) a1 N2; grind
  have aN0 := Rat.mul_nonneg a0 N0
  have k2 : (a * Nm + b) * u * ((e * k + 2 * ab W + 1 / 100) * u) ≤ 1 / 1000 * u := by
    have := mul_le (a := (a * Nm + b) * u) (b := 50 * u) (c := (e * k + 2 * ab W + 1 / 100) * u) (d := 8 * u) (Rat.mul_nonneg (by grind) (Rat.le_of_lt U)) (by decide +kernel)
      (Rat.mul_le_mul_of_nonneg_right (by grind) (Rat.le_of_lt U)) (Rat.mul_le_mul_of_nonneg_right (by grind) (Rat.le_of_lt U))
    exact Rat.le_trans this (by decide +kernel)
  have k3 := Rat.mul_le_mul_of_nonneg_right N2 (show 0 ≤ 1 / 100 * u by decide +kernel)
  have s1 := ab_add (N * (w - W) + (n / s - N) * W) ((n / s - N) * (w - W)); have s2 := ab_add (N * (w - W)) ((n / s - N) * W)
  have h1 : ab (n / s * w - N * W) ≤ ((a + 2) * (Nm * ab W) + b * ab W + e * (k * Nm) + 22 / 1000) * u := by
    rw [show n / s * w - N * W = N * (w - W) + (n / s - N) * W + (n / s - N) * (w - W) by grind]; grind
  have s3 := ab_add (N * W) (n / s * w - N * W); rw [show N * W + (n / s * w - N * W) = n / s * w by grind] at s3
  have k4 : ((a + 2) * (Nm * ab W) + b * ab W + e * (k * Nm) + 22 / 1000) * u ≤ 1 / 1000 := by
    have c1 := mul_le (a := a + 2) (b := 12) (c := Nm * ab W) (d := 2) (by grind) (by decide +kernel) (by grind) nw
    have c2 := mul_le b0 (show (0 : Rat) ≤ 1 by decide +kernel) b1 W1
    have c3 := mul_le ek.1 (show (0 : Rat) ≤ 2 by decide +kernel) ek.2 N2
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (show _ ≤ (100 : Rat) by grind) (Rat.le_of_lt U)) (by decide +kernel)
  have h2 := part_scaled (x := n / s * w) hs (by rw [show s * (n / s * w) = s * (n / s) * w by grind, es]; exact hp) (by grind)
  have h3 := Rat.mul_le_mul_of_nonneg_left (show ab (n / s * w) ≤ Nm * ab W + 1 / 1000 by grind) (Rat.le_of_lt U)
  have h4 := ab_via (p / s) (n / s * w) (N * W)
  have : 2 * speck ≤ 1 / 1000 * u := by decide +kernel
  exact ⟨by grind, t0⟩

/-- the value of a lattice line: the exact one, the most it can be, and the part that gets the error of the factors -/
def planeP (f g : Flat) (x : Rat) : Rat := f.c * (1 - fade x) + f.a * (x * (1 - fade x)) + g.c * fade x + g.a * ((x - 1) * fade x)
def planeQ (f g : Flat) (x : Rat) : Rat := f.b * (1 - fade x) + g.b * fade x
def mostP (f g : Flat) (x : Rat) : Rat := f.c * (1 - fade x) + f.a * (x * (1 - fade x)) + g.c * fade x + g.a * ((1 - x) * fade x)
def partP (f g : Flat) (x : Rat) : Rat := f.c + f.a * x + g.c + g.a * (1 - x)

/-- a product with a factor: `A` is the most it can be and `K` what the error of the factor adds -/
structure Term (s p T A K : Rat) : Prop where
  off : ab (p / s - T) ≤ (5 * A + K + 7 / 200) * u
  most : ab T ≤ A
  A0 : 0 ≤ A
  A1 : A ≤ 1
  K0 : 0 ≤ K
  K1 : K ≤ 5

theorem term_of {s n N Nm w W k e p : Rat} (hs : Scale s) (hn : ab (n / s - N) ≤ (2 * Nm + 1 / 100) * u) (hN : ab N ≤ Nm) (h : 0 ≤ Nm ∧ Nm ≤ 1)
    (hw : Weight w W k e) (e0 : 0 ≤ e) (e1 : e ≤ 5) (hp : p = n * w ∨ Rounds (n * w) p) : Term s p (N * W) (Nm * ab W) (e * (k * Nm)) := by
  have t := weight_term hs hn hN (by grind) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hw e0 e1 hp
  have W0 := ab_nonneg W; have W1 := hw.most
  have kn : 0 ≤ k * Nm ∧ k * Nm ≤ 1 := ⟨Rat.mul_nonneg hw.k0 h.1, by have := mul_le hw.k0 (show (0 : Rat) ≤ 1 by decide +kernel) hw.k1 h.2; grind⟩
  refine ⟨Rat.le_trans t.1 (Rat.mul_le_mul_of_nonneg_right (by grind) (Rat.le_of_lt u_pos)), t.2, Rat.mul_nonneg h.1 W0, ?_, Rat.mul_nonneg e0 kn.1, ?_⟩
  · have := mul_le h.1 (show (0 : Rat) ≤ 1 by decide +kernel) h.2 W1; grind
  · have := mul_le e0 (show (0 : Rat) ≤ 1 by decide +kernel) e1 kn.2; grind

theorem two_terms {s p1 p2 r T1 T2 A1 A2 K1 K2 : Rat} (hs : Scale s) (h : Rounds (p1 + p2) r) (t1 : Term s p1 T1 A1 K1) (t2 : Term s p2 T2 A2 K2) :
    ab (r / s - (T1 + T2)) ≤ (6 * (A1 + A2) + (K1 + K2) + 8 / 100) * u ∧ ab (T1 + T2) ≤ A1 + A2 := by
  have a := ab_add T1 T2
  have b := t1.most; have c := t2.most; have d := t1.A1; have e := t2.A1; have f := t1.K1; have g := t2.K1
  exact ⟨Rat.le_trans (sum_off hs h t1.off t2.off (m := A1 + A2) (by grind) (by grind) (by grind)) (Rat.mul_le_mul_of_nonneg_right (by grind) (Rat.le_of_lt u_pos)), by grind⟩

theorem four_terms {s p1 p2 p3 p4 s1 s2 r T1 T2 T3 T4 A1 A2 A3 A4 K1 K2 K3 K4 : Rat} (hs : Scale s) (h1 : Rounds (p1 + p2) s1) (h2 : Rounds (s1 + p3) s2) (h3 : Rounds (s2 + p4) r)
    (t1 : Term s p1 T1 A1 K1) (t2 : Term s p2 T2 A2 K2) (t3 : Term s p3 T3 A3 K3) (t4 : Term s p4 T4 A4 K4) :
    ab (r / s - (T1 + T2 + T3 + T4)) ≤ (8 * (A1 + A2 + A3 + A4) + (K1 + K2 + K3 + K4) + 4 / 25) * u ∧ ab (T1 + T2 + T3 + T4) ≤ A1 + A2 + A3 + A4 := by
  have a := two_terms hs h1 t1 t2
  have b1 := t3.most; have b2 := t4.most; have c1 := t1.A1; have c2 := t2.A1; have c3 := t3.A1; have c4 := t4.A1; have d1 := t1.K1; have d2 := t2.K1; have d3 := t3.K1; have d4 := t4.K1
  have e1 := t1.A0; have e2 := t2.A0; have e3 := t3.A0; have e4 := t4.A0
  have r1 := ab_add (T1 + T2) T3; have r2 := ab_add (T1 + T2 + T3) T4
  have u1 := sum_off hs h2 a.1 t3.off (m := A1 + A2 + A3) (by grind) (by grind) (by grind)
  have u2 := sum_off hs h3 u1 t4.off (m := A1 + A2 + A3 + A4) (by grind) (by grind) (by grind)
  exact ⟨Rat.le_trans u2 (Rat.mul_le_mul_of_nonneg_right (by grind) (Rat.le_of_lt u_pos)), by grind⟩

theorem lines_known {s d e x : Rat} (hs : Scale s) (d0 : 0 ≤ d) (d1 : d ≤ 1) {g0 g1 h0 h1 : Vec} (hg0 : g0.Two) (hg1 : g1.Two) (hh0 : h0.Two) (hh1 : h1.Two) {n0 n1 : Flat}
    (N0 : Node s d g0 h0 n0) (N1 : Node s d g1 h1 n1) (x0 : 0 ≤ x) (x1 : x ≤ 1) (e0 : 0 ≤ e) (e1 : e ≤ 5) (he : ∀ r, FADE all x r → ab (r - fade x) ≤ e * u) {w : Weights}
    (hw : factors all x w) {p q : Rat} (hp : lineP all n0 n1 w p) (hq : lineQ all n0 n1 w q) :
    let f := flat d g0 h0; let g := flat d g1 h1; let F := flatAb d g0 h0; let G := flatAb d g1 h1
    (ab (p / s - planeP f g x) ≤ (8 * mostP F G x + (e * partP F G x + 4 / 25)) * u ∧ ab (planeP f g x) ≤ mostP F G x) ∧
    (ab (q / s - planeQ f g x) ≤ (8 * planeQ F G x + (e * (F.b + G.b) + 4 / 25)) * u ∧ ab (planeQ f g x) ≤ planeQ F G x) := by
  intro f g F G
  obtain ⟨p1, i1, p2, i2, s1, i3, p3, i4, s2, i5, p4, i6, i7⟩ := hp
  obtain ⟨q1, k1, q2, k2, k3⟩ := hq
  obtain ⟨w0, w1, w2, w3⟩ := factors_off x0 x1 hw e0 e1 he
  have Gf := flatAb_ge d0 d1 g0 h0; have Gg := flatAb_ge d0 d1 g1 h1
  have Lf := flatAb_le d0 d1 hg0 hh0; have Lg := flatAb_le d0 d1 hg1 hh1
  have f0 := fade_nonneg x0; have f1 := fade_le x1
  have t := four_terms hs i3.near i5.near i7.near (term_of hs N0.c Gf.2.2 Lf.2.2 w0 e0 e1 i1) (term_of hs N0.a Gf.1 Lf.1 w1 e0 e1 i2)
    (term_of hs N1.c Gg.2.2 Lg.2.2 w2 e0 e1 i4) (term_of hs N1.a Gg.1 Lg.1 w3 e0 e1 i6)
  have v := two_terms hs k3.near (term_of hs N0.b Gf.2.1 Lf.2.1 w0 e0 e1 k1) (term_of hs N1.b Gg.2.1 Lg.2.1 w2 e0 e1 k2)
  have a0 : ab (1 - fade x) = 1 - fade x := ab_of_nonneg (by grind)
  have a1 : ab (x * (1 - fade x)) = x * (1 - fade x) := ab_of_nonneg (Rat.mul_nonneg x0 (by grind))
  have a2 : ab (fade x) = fade x := ab_of_nonneg f0
  have a3 : ab ((x - 1) * fade x) = (1 - x) * fade x := by rw [ab_mul, a2, ab_of_nonpos (show x - 1 ≤ 0 by grind)]; grind
  rw [a0, a1, a2, a3] at t; rw [a0, a2] at v
  have e1 : e * (1 * (flatAb d g0 h0).c) + e * (x * (flatAb d g0 h0).a) + e * (1 * (flatAb d g1 h1).c) + e * ((1 - x) * (flatAb d g1 h1).a) = e * partP F G x := by
    show _ = e * ((flatAb d g0 h0).c + (flatAb d g0 h0).a * x + (flatAb d g1 h1).c + (flatAb d g1 h1).a * (1 - x)); grind
  have e2 : e * (1 * (flatAb d g0 h0).b) + e * (1 * (flatAb d g1 h1).b) = e * (F.b + G.b) := by
    show _ = e * ((flatAb d g0 h0).b + (flatAb d g1 h1).b); grind
  rw [e1] at t; rw [e2] at v
  have pos : 0 ≤ planeQ F G x := Rat.add_nonneg (Rat.mul_nonneg Lf.2.1.1 (by grind)) (Rat.mul_nonneg Lg.2.1.1 f0)
  have U := Rat.le_of_lt u_pos
  refine ⟨⟨Rat.le_trans t.1 (Rat.mul_le_mul_of_nonneg_right ?_ U), t.2⟩, ⟨Rat.le_trans v.1 (Rat.mul_le_mul_of_nonneg_right ?_ U), v.2⟩⟩
  · show 8 * mostP F G x + _ + _ ≤ _; grind
  · show 6 * planeQ F G x + _ + _ ≤ _; grind

/-! ## A place -/

theorem lines_top : ((List.range 32).all fun i => (List.range 32).all fun k => Nat.ble (oursOff i * (2000 + 2 * (way k).2.2) + oursOff k * (2000 + 2 * (way i).2.2)) 1709000) = true := by
  decide +kernel

theorem lines_sum {i k : Nat} {x z : Rat} (hx : Part i x) (hz : Part k z) :
    (oursOff i : Rat) / 100 * (2 + 2 * mid z) + (oursOff k : Rat) / 100 * (2 + 2 * mid x) ≤ 1709 / 100 := by
  have h := List.all_eq_true.1 lines_top _ (List.mem_range.2 hx.lt)
  have h := Nat.le_of_ble_eq_true (List.all_eq_true.1 h _ (List.mem_range.2 hz.lt))
  have a := hx.mid; have c := hz.mid
  generalize way i = p at *; generalize way k = r at *; generalize oursOff i = f at *; generalize oursOff k = g at *
  have h : ((f * (2000 + 2 * r.2.2) + g * (2000 + 2 * p.2.2) : Nat) : Rat) ≤ (1709000 : Nat) := by exact_mod_cast h
  push_cast at h
  have pos : ∀ n : Nat, (0 : Rat) ≤ (n : Rat) / 100 := by
    intro n
    have : (0 : Rat) ≤ n := by exact_mod_cast Nat.zero_le n
    grind
  have h1 := Rat.mul_le_mul_of_nonneg_left (show 2 + 2 * mid z ≤ 2 + 2 * ((r.2.2 : Rat) / 1000) by grind) (pos f)
  have h2 := Rat.mul_le_mul_of_nonneg_left (show 2 + 2 * mid x ≤ 2 + 2 * ((p.2.2 : Rat) / 1000) by grind) (pos g)
  have n : ((1709000 : Nat) : Rat) = 1709000 := rfl
  grind

/-- the exact products of `fourProducts`, for the planes `f` of the four lattice points -/
def exactProducts (f : Nat → Nat → Flat) (x z : Rat) : Rat × Rat × Rat × Rat :=
  (planeP (f 0 0) (f 1 0) x * (1 - fade z), planeQ (f 0 0) (f 1 0) x * (z * (1 - fade z)), planeP (f 0 1) (f 1 1) x * fade z, planeQ (f 0 1) (f 1 1) x * ((z - 1) * fade z))

/-- four numbers `p` with the scale `s` that should be `T`. They are at most `M` and off by `E`, and together those are at most `perlinMax` and `linesMost` -/
structure FourOff (s : Rat) (p T M E : Rat × Rat × Rat × Rat) (mm em : Rat) : Prop where
  o0 : Off (p.1 / s) T.1 M.1 E.1
  o1 : Off (p.2.1 / s) T.2.1 M.2.1 E.2.1
  o2 : Off (p.2.2.1 / s) T.2.2.1 M.2.2.1 E.2.2.1
  o3 : Off (p.2.2.2 / s) T.2.2.2 M.2.2.2 E.2.2.2
  most : M.1 + M.2.1 + M.2.2.1 + M.2.2.2 ≤ mm
  off : E.1 + E.2.1 + E.2.2.1 + E.2.2.2 ≤ em

def linesMost : Rat := 29

theorem exact_sum (g : Corners) (d x z : Rat) :
    let T := exactProducts (flats g d) x z; T.1 + T.2.1 + T.2.2.1 + T.2.2.2 = noise g x d z := by
  rw [noise_flat]; unfold exactProducts planeP planeQ onFlat Flat.at
  generalize flats g d 0 0 = a; generalize flats g d 1 0 = b; generalize flats g d 0 1 = c; generalize flats g d 1 1 = e
  generalize fade x = X; generalize fade z = Z
  dsimp only; unfold lerp; grind

/-- **Rounding with the factors**: the four products together are at most 29 units of 2^-24 off -/
theorem lines_off {s d : Rat} (hs : Scale s) (d0 : 0 ≤ d) (d1 : d ≤ 1) {g : Corners} (hg : ∀ i j k, (g i j k).Two) {n : Nat → Nat → Flat}
    (hn : ∀ i < 2, ∀ k < 2, Node s d (g i 0 k) (g i 1 k) (n i k)) {x z : Rat} {r : Rat × Rat × Rat × Rat} (x0 : 0 ≤ x) (x1 : x ≤ 1) (z0 : 0 ≤ z) (z1 : z ≤ 1)
    (h : fourProducts all n x z r) : ∃ M E, FourOff s r (exactProducts (flats g d) x z) M E perlinMax linesMost := by
  obtain ⟨i, hx⟩ := partOf x0 x1; obtain ⟨k, hz⟩ := partOf z0 z1
  obtain ⟨w, hw, v, hv, p0, h0, q0, h1, p1, h2, q1, h3, r0, k0, r1, k1, r2, k2, r3, k3, rfl⟩ := h
  have ox : 0 ≤ (oursOff i : Rat) / 100 ∧ (oursOff i : Rat) / 100 ≤ 5 ∧ ∀ r, FADE all x r → ab (r - fade x) ≤ (oursOff i : Rat) / 100 * u := by
    have t := (off_top i hx.lt).2
    have t2 : ((oursOff i : Nat) : Rat) ≤ (500 : Nat) := by exact_mod_cast t
    have t4 : (0 : Rat) ≤ oursOff i := by exact_mod_cast Nat.zero_le _
    have n2 : ((500 : Nat) : Rat) = 500 := rfl
    refine ⟨by grind, by grind, fun r hr => ?_⟩
    obtain ⟨e, _, _, h1, _, h2⟩ := hx.ours r hr
    exact Rat.le_trans h1 (Rat.mul_le_mul_of_nonneg_right h2 (Rat.le_of_lt u_pos))
  have oz : 0 ≤ (oursOff k : Rat) / 100 ∧ (oursOff k : Rat) / 100 ≤ 5 ∧ ∀ r, FADE all z r → ab (r - fade z) ≤ (oursOff k : Rat) / 100 * u := by
    have t := (off_top k hz.lt).2
    have t2 : ((oursOff k : Nat) : Rat) ≤ (500 : Nat) := by exact_mod_cast t
    have t4 : (0 : Rat) ≤ oursOff k := by exact_mod_cast Nat.zero_le _
    have n2 : ((500 : Nat) : Rat) = 500 := rfl
    refine ⟨by grind, by grind, fun r hr => ?_⟩
    obtain ⟨e, _, _, h1, _, h2⟩ := hz.ours r hr
    exact Rat.le_trans h1 (Rat.mul_le_mul_of_nonneg_right h2 (Rat.le_of_lt u_pos))
  have tab := lines_sum hx hz
  generalize (oursOff i : Rat) / 100 = e at *; generalize (oursOff k : Rat) / 100 = f at *
  have L0 := lines_known hs d0 d1 (hg 0 0 0) (hg 1 0 0) (hg 0 1 0) (hg 1 1 0) (hn 0 (by omega) 0 (by omega)) (hn 1 (by omega) 0 (by omega)) x0 x1 ox.1 ox.2.1 ox.2.2 hw h0 h1
  have L1 := lines_known hs d0 d1 (hg 0 0 1) (hg 1 0 1) (hg 0 1 1) (hg 1 1 1) (hn 0 (by omega) 1 (by omega)) (hn 1 (by omega) 1 (by omega)) x0 x1 ox.1 ox.2.1 ox.2.2 hw h2 h3
  dsimp only at L0 L1
  obtain ⟨v0, v1, v2, v3⟩ := factors_off z0 z1 hv oz.1 oz.2.1 oz.2.2
  have fx := fade_nonneg x0; have fx' := fade_le x1; have fz := fade_nonneg z0; have fz' := fade_le z1
  have x' : 0 ≤ 1 - x := by grind
  have z' : 0 ≤ 1 - z := by grind
  -- what the corners can give
  have C00 := corner_ge d0 d1 (hg 0 0 0) (hg 0 1 0) x0 z0; have C10 := corner_ge d0 d1 (hg 1 0 0) (hg 1 1 0) x' z0
  have C01 := corner_ge d0 d1 (hg 0 0 1) (hg 0 1 1) x0 z'; have C11 := corner_ge d0 d1 (hg 1 0 1) (hg 1 1 1) x' z'
  have c0 := (corner_sides (x := x) (z := z) d0 d1 x0 x1 z0).1; have c1 := (corner_sides (x := x) (z := 1 - z) d0 d1 x0 x1 z').1
  have c2 := (corner_sides (x := z) (z := x) d0 d1 z0 z1 x0).2; have c3 := (corner_sides (x := z) (z := 1 - x) d0 d1 z0 z1 x').2
  have top := lerp_mono fz fz' (lerp_mono fx fx' C00 C10) (lerp_mono fx fx' C01 C11)
  rw [high_corner] at top
  have top := Rat.le_trans top (high_le x0 x1 d0 d1 z0 z1)
  have F00 := flatAb_le d0 d1 (hg 0 0 0) (hg 0 1 0); have F10 := flatAb_le d0 d1 (hg 1 0 0) (hg 1 1 0)
  have F01 := flatAb_le d0 d1 (hg 0 0 1) (hg 0 1 1); have F11 := flatAb_le d0 d1 (hg 1 0 1) (hg 1 1 1)
  have ef : exactProducts (flats g d) x z = (planeP (flat d (g 0 0 0) (g 0 1 0)) (flat d (g 1 0 0) (g 1 1 0)) x * (1 - fade z), planeQ (flat d (g 0 0 0) (g 0 1 0)) (flat d (g 1 0 0) (g 1 1 0)) x * (z * (1 - fade z)),
    planeP (flat d (g 0 0 1) (g 0 1 1)) (flat d (g 1 0 1) (g 1 1 1)) x * fade z, planeQ (flat d (g 0 0 1) (g 0 1 1)) (flat d (g 1 0 1) (g 1 1 1)) x * ((z - 1) * fade z)) := rfl
  rw [ef]
  generalize flatAb d (g 0 0 0) (g 0 1 0) = A at *; generalize flatAb d (g 1 0 0) (g 1 1 0) = B at *; generalize flatAb d (g 0 0 1) (g 0 1 1) = C at *; generalize flatAb d (g 1 0 1) (g 1 1 1) = D at *
  have q1 : ∀ {a t : Rat}, 0 ≤ a ∧ a ≤ 1 → 0 ≤ t → t ≤ 1 → 0 ≤ a * t ∧ a * t ≤ 1 := fun {a t} h1 h2 h3 =>
    ⟨Rat.mul_nonneg h1.1 h2, by have := mul_le h1.1 (show (0 : Rat) ≤ 1 by decide +kernel) h1.2 h3; grind⟩
  have part4 : ∀ {F G : Flat}, ((0 ≤ F.a ∧ F.a ≤ 1) ∧ (0 ≤ F.b ∧ F.b ≤ 1) ∧ (0 ≤ F.c ∧ F.c ≤ 1)) → ((0 ≤ G.a ∧ G.a ≤ 1) ∧ (0 ≤ G.b ∧ G.b ≤ 1) ∧ (0 ≤ G.c ∧ G.c ≤ 1)) →
      (0 ≤ partP F G x ∧ partP F G x ≤ 4) ∧ (0 ≤ F.b + G.b ∧ F.b + G.b ≤ 4) ∧ (0 ≤ mostP F G x ∧ mostP F G x ≤ 2) ∧ (0 ≤ planeQ F G x ∧ planeQ F G x ≤ 2) := by
    intro F G h1 h2
    have a1 := q1 h1.1 x0 x1; have a2 := q1 h2.1 x' (by grind)
    have e1 : mostP F G x = lerp (fade x) (F.c + F.a * x) (G.c + G.a * (1 - x)) := by unfold mostP lerp; grind
    have e2 : planeQ F G x = lerp (fade x) F.b G.b := by unfold planeQ lerp; grind
    rw [e1, e2]
    exact ⟨by unfold partP; constructor <;> grind, by constructor <;> grind, ⟨lerp_nonneg fx fx' (by grind) (by grind), lerp_most fx fx' (by grind) (by grind)⟩,
      ⟨lerp_nonneg fx fx' h1.2.1.1 h2.2.1.1, lerp_most fx fx' (by grind) (by grind)⟩⟩
  have K0 := part4 F00 F10; have K1 := part4 F01 F11
  have eb : ∀ {t : Rat}, 0 ≤ t ∧ t ≤ 4 → 0 ≤ e * t + 4 / 25 ∧ e * t + 4 / 25 ≤ 30 := by
    intro t ht
    have a1 := Rat.mul_nonneg ox.1 ht.1; have a2 := mul_le ox.1 (show (0 : Rat) ≤ 4 by decide +kernel) ox.2.1 ht.2
    constructor <;> grind
  have ten : (0 : Rat) ≤ 8 ∧ (8 : Rat) ≤ 10 := by decide +kernel
  have T0 := weight_term hs L0.1.1 L0.1.2 K0.2.2.1.2 ten.1 ten.2 (eb K0.1).1 (eb K0.1).2 v0 oz.1 oz.2.1 k0
  have T1 := weight_term hs L0.2.1 L0.2.2 K0.2.2.2.2 ten.1 ten.2 (eb K0.2.1).1 (eb K0.2.1).2 v1 oz.1 oz.2.1 k1
  have T2 := weight_term hs L1.1.1 L1.1.2 K1.2.2.1.2 ten.1 ten.2 (eb K1.1).1 (eb K1.1).2 v2 oz.1 oz.2.1 k2
  have T3 := weight_term hs L1.2.1 L1.2.2 K1.2.2.2.2 ten.1 ten.2 (eb K1.2.1).1 (eb K1.2.1).2 v3 oz.1 oz.2.1 k3
  have a0 : ab (1 - fade z) = 1 - fade z := ab_of_nonneg (by grind)
  have a1 : ab (z * (1 - fade z)) = z * (1 - fade z) := ab_of_nonneg (Rat.mul_nonneg z0 (by grind))
  have a2 : ab (fade z) = fade z := ab_of_nonneg fz
  have a3 : ab ((z - 1) * fade z) = (1 - z) * fade z := by rw [ab_mul, a2, ab_of_nonpos (show z - 1 ≤ 0 by grind)]; grind
  rw [a0] at T0; rw [a1] at T1; rw [a2] at T2; rw [a3] at T3
  refine ⟨(_, _, _, _), (_, _, _, _), ⟨T0.2, T0.1⟩, ⟨T1.2, T1.1⟩, ⟨T2.2, T2.1⟩, ⟨T3.2, T3.1⟩, ?_, ?_⟩
  · -- the most
    refine Rat.le_trans ?_ top
    show mostP A B x * (1 - fade z) + planeQ A B x * (z * (1 - fade z)) + mostP C D x * fade z + planeQ C D x * ((1 - z) * fade z) ≤ _
    unfold mostP planeQ lerp; grind
  · -- the errors
    have s1 : partP A B x + (A.b + B.b) * z ≤ 2 + 2 * z := by unfold partP; grind
    have s2 : partP C D x + (C.b + D.b) * (1 - z) ≤ 2 + 2 * (1 - z) := by unfold partP; grind
    have s3 := lerp_mono fz fz' s1 s2
    have s4 := lerp_mono fx fx' (Rat.le_trans (show A.a * x + A.b * z + A.c + (C.a * x + C.b * (1 - z) + C.c) ≤ corner d x z + corner d x (1 - z) by grind) c2)
      (Rat.le_trans (show B.a * (1 - x) + B.b * z + B.c + (D.a * (1 - x) + D.b * (1 - z) + D.c) ≤ corner d (1 - x) z + corner d (1 - x) (1 - z) by grind) c3)
    have m1 : lerp (fade z) (2 + 2 * z) (2 + 2 * (1 - z)) = 2 + 2 * mid z := by unfold mid lerp; grind
    have m2 : lerp (fade x) (2 + 2 * x) (2 + 2 * (1 - x)) = 2 + 2 * mid x := by unfold mid lerp; grind
    rw [m1] at s3; rw [m2] at s4
    have s5 := Rat.mul_le_mul_of_nonneg_left s3 ox.1; have s6 := Rat.mul_le_mul_of_nonneg_left s4 oz.1
    have mz := mid_half z0 z1
    have mz' : (1 - fade z) + z * (1 - fade z) + fade z + (1 - z) * fade z = 1 + mid z := by unfold mid lerp; grind
    have t1 : mostP A B x * (1 - fade z) + planeQ A B x * (z * (1 - fade z)) + mostP C D x * fade z + planeQ C D x * ((1 - z) * fade z) ≤ perlinMax := by
      refine Rat.le_trans ?_ top
      unfold mostP planeQ lerp; grind
    have t2 : e * partP A B x * (1 - fade z) + e * (A.b + B.b) * (z * (1 - fade z)) + e * partP C D x * fade z + e * (C.b + D.b) * ((1 - z) * fade z) ≤ e * (2 + 2 * mid z) := by
      refine Rat.le_trans ?_ s5; unfold lerp; grind
    have t3 : f * (1 * mostP A B x) + f * (z * planeQ A B x) + f * (1 * mostP C D x) + f * ((1 - z) * planeQ C D x) ≤ f * (2 + 2 * mid x) := by
      refine Rat.le_trans ?_ s6; unfold mostP planeQ lerp; grind
    have pm : 11 * perlinMax ≤ 11401 / 1000 := by decide +kernel
    show _ + _ + _ + _ ≤ linesMost
    unfold linesMost
    generalize mostP A B x = P0 at *; generalize mostP C D x = P1 at *; generalize planeQ A B x = Q0 at *; generalize planeQ C D x = Q1 at *
    generalize partP A B x = R0 at *; generalize partP C D x = R1 at *
    clear T0 T1 T2 T3 L0 L1 K0 K1 s1 s2 s3 s4 s5 s6 top C00 C10 C01 C11 F00 F10 F01 F11
    grind

end MeasureProof
