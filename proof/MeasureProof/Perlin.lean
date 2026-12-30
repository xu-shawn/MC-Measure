import MeasureProof.Mix

/-! # Rounding in a noise of cubiomes

`game_off`: `samplePerlinf` in lib/biomenoise.c is at most `GAME_OFF` = 118 units of 2^-24 off for a noise of amplitude 1, for the place in the lattice
cell that it has after its own rounding. -/

namespace MeasureProof

section
variable {m : Type → Type} [Monad m] (A : Arith m)

/-- `gradDotf`: `g[h][0] * x + g[h][1] * y + g[h][2] * z`. The products are with 1, -1 or 0, so nothing is rounded there -/
def gradDotf (g : Vec) (x y z : Rat) : m Rat := do A.add (← A.add (g.x * x) (g.y * y)) (g.z * z)

/-- the second part of `samplePerlinf`: the noise at `dx dy dz` in a lattice cell with these gradients -/
def cellNoise (g : Corners) (dx dy dz : Rat) : m Rat := do
  let tx ← smoothstepf A dx
  let ty ← smoothstepf A dy
  let tz ← smoothstepf A dz
  let x1 ← A.sub dx 1
  let y1 ← A.sub dy 1
  let v := fun k z1 => do
    mixf A ty
      (← mixf A tx (← gradDotf A (g 0 0 k) dx dy z1) (← gradDotf A (g 1 0 k) x1 dy z1))
      (← mixf A tx (← gradDotf A (g 0 1 k) dx y1 z1) (← gradDotf A (g 1 1 k) x1 y1 z1))
  mixf A tz (← v 0 dz) (← v 1 (← A.sub dz 1))
end

/-- a distance to a lattice point: rounded, and never over 1 -/
def Dist (x X : Rat) : Prop := ab X ≤ 1 ∧ ab (x - X) ≤ u * ab X + speck

theorem Dist.refl {x : Rat} (h0 : 0 ≤ x) (h1 : x ≤ 1) : Dist x x := ⟨by rw [ab_of_nonneg h0]; exact h1, by
  rw [show x - x = 0 by grind, ab_zero]; exact Rat.add_nonneg (Rat.mul_nonneg (Rat.le_of_lt u_pos) (ab_nonneg x)) (by decide +kernel)⟩
theorem Dist.sub {x r : Rat} (h0 : 0 ≤ x) (h1 : x ≤ 1) (h : Rounds (x - 1) r) : Dist r (x - 1) :=
  have a : ab (x - 1) ≤ 1 := by rw [ab_le]; constructor <;> grind
  ⟨a, h.part (by grind)⟩

/-- two numbers of which one is multiplied with 1 or -1 -/
theorem unit_off {g x X : Rat} (hg : ab g = 1) (h : Dist x X) : ab (g * X) = ab X ∧ ab (g * x - g * X) ≤ u * ab X + speck := by
  have e : g * x - g * X = g * (x - X) := by grind
  have h2 := h.2
  exact ⟨by rw [ab_mul, hg]; grind, by rw [e, ab_mul, hg]; grind⟩

theorem pair_off {a b A B p q r s : Rat} (h3 : ab A = p) (h4 : ab B = q) (h5 : ab (a - A) ≤ u * p + speck)
    (h6 : ab (b - B) ≤ u * q + speck) (h7 : p + q ≤ s) (s1 : s ≤ 3) (hr : Rounds (a + b) r) : Off r (A + B) s (2 * s + 1 / 100) := by
  have h : Off (a + b) (A + B) s (s + 1 / 1000) := ⟨by have := ab_add A B; grind, by
    have := ab_add (a - A) (b - B); rw [show a - A + (b - B) = a + b - (A + B) by grind] at this
    rw [u_val] at *; unfold speck at *; grind⟩
  have b := h.abs
  exact (h.near (Rat.le_trans (hr.part (by rw [u_val] at b; grind)) (by unfold speck; grind)) (by grind)).more Rat.le_refl (by grind)

theorem two_le3 {a b c : Rat} (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) (h0 : 0 ≤ a) (h1 : 0 ≤ b) (h2 : 0 ≤ c) : 0 ≤ two a b c ∧ two a b c ≤ 2 := by
  unfold two; rcases min_cases b c with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h4] <;> rcases min_cases a _ with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> rw [h6] <;> constructor <;> grind

/-- **What a gradient gives** is at most twice its largest value off -/
theorem dot_off {g : Vec} (hg : g.Two) {x y z X Y Z r : Rat} (hx : Dist x X) (hy : Dist y Y) (hz : Dist z Z) (h : gradDotf all g x y z r) :
    Off r (g.dot X Y Z) (two (ab X) (ab Y) (ab Z)) (2 * two (ab X) (ab Y) (ab Z) + 1 / 100) := by
  obtain ⟨s, h1, h2⟩ := h
  have t := two_ge (ab X) (ab Y) (ab Z)
  have t3 := (two_le3 hx.1 hy.1 hz.1 (ab_nonneg _) (ab_nonneg _) (ab_nonneg _)).2
  unfold Vec.dot
  rcases hg with ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩
  · obtain ⟨a2, a3⟩ := unit_off g1 hx; obtain ⟨b2, b3⟩ := unit_off g2 hy
    have e : g.z * z = 0 := by rw [g3]; grind
    rw [h2.2.2 e, g3, Rat.zero_mul, Rat.add_zero]
    exact pair_off a2 b2 a3 b3 t.1 (by grind) h1.near
  · obtain ⟨a2, a3⟩ := unit_off g1 hx; obtain ⟨b2, b3⟩ := unit_off g3 hz
    have e : g.y * y = 0 := by rw [g2]; grind
    have h2 := h2.near
    rw [h1.2.2 e] at h2
    rw [g2, Rat.zero_mul, Rat.add_zero]
    exact pair_off a2 b2 a3 b3 t.2.1 (by grind) h2
  · obtain ⟨a2, a3⟩ := unit_off g2 hy; obtain ⟨b2, b3⟩ := unit_off g3 hz
    have e : g.x * x = 0 := by rw [g1]; grind
    have h2 := h2.near
    rw [h1.2.1 e] at h2
    rw [g1, Rat.zero_mul, Rat.zero_add]
    exact pair_off a2 b2 a3 b3 t.2.2 (by grind) h2

/-! ## Three steps -/

theorem two_sides {x y z : Rat} (x0 : 0 ≤ x) (x1 : x ≤ 1) (y0 : 0 ≤ y) (z0 : 0 ≤ z) : two x y z + two (1 - x) y z ≤ 1 + 2 * y + 2 * z := by
  have := Ex.le_min x0 (Ex.le_min y0 z0); have := Ex.le_min (show 0 ≤ 1 - x by grind) (Ex.le_min y0 z0)
  unfold two; grind

/-- one step, for values that are off by `k` times the most they can be, and some more -/
theorem stepOff {s T t a b A B ma mb k ca cb D E et r : Rat} (hs : Scale s) (h : mixf all t (s * a) (s * b) (s * r)) (T0 : 0 ≤ T) (T1 : T ≤ 1) (t0 : 0 ≤ et) (t1 : et ≤ 100) (ht : ab (t - T) ≤ et * u)
    (ha : Off a A ma (k * ma + ca)) (hb : Off b B mb (k * mb + cb)) (hm : ma + mb ≤ D) (hD : D ≤ 8) (he : k * (ma + mb) + ca + cb ≤ 2000) (hE : et + 2 * T ≤ E) :
    Off r (lerp T A B) (lerp T ma mb) ((k + 1) * lerp T ma mb + lerp T ca cb + E * D + 1 / 16) := by
  refine (mix_off hs h T0 T1 t0 t1 ht ha hb (by grind) (by grind)).more Rat.le_refl ?_
  have := mul_le (a := et + 2 * T) (b := E) (c := ma + mb) (d := D) (by grind) (by have := ha.m0; have := hb.m0; grind) hE hm
  unfold lerp; grind

/-- a noise with corners that are at most `m i j k` -/
theorem three_levels {x y z tx ty tz ex ey ez Ex' Ey Ez r v0 v1 : Rat} {X Y Z : Nat → Rat} {q V m : Nat → Nat → Nat → Rat} {a : Nat → Nat → Rat} {i j k : Nat}
    (hx : Part i x) (hy : Part j y) (hz : Part k z) (eX : X 0 = x ∧ X 1 = 1 - x) (eY : Y 0 = y ∧ Y 1 = 1 - y) (eZ : Z 0 = z ∧ Z 1 = 1 - z)
    (ex0 : 0 ≤ ex) (ex1 : ex ≤ 30) (htx : ab (tx - fade x) ≤ ex * u) (hEx : ex + 2 * fade x ≤ Ex')
    (ey0 : 0 ≤ ey) (ey1 : ey ≤ 30) (hty : ab (ty - fade y) ≤ ey * u) (hEy : ey + 2 * fade y ≤ Ey)
    (ez0 : 0 ≤ ez) (ez1 : ez ≤ 30) (htz : ab (tz - fade z) ≤ ez * u) (hEz : ez + 2 * fade z ≤ Ez) (big : Ex' ≤ 40 ∧ Ey ≤ 40 ∧ Ez ≤ 40)
    (hq : ∀ i < 2, ∀ j < 2, ∀ k < 2, Off (q i j k) (V i j k) (m i j k) (2 * m i j k + 1 / 100))
    (S1 : ∀ j < 2, ∀ k < 2, m 0 j k + m 1 j k ≤ 1 + 2 * Y j + 2 * Z k) (S2 : ∀ i < 2, ∀ k < 2, m i 0 k + m i 1 k ≤ 1 + 2 * X i + 2 * Z k)
    (S3 : ∀ i < 2, ∀ j < 2, m i j 0 + m i j 1 ≤ 1 + 2 * X i + 2 * Y j)
    (h1 : ∀ j < 2, ∀ k < 2, mixf all tx (1 * q 0 j k) (1 * q 1 j k) (1 * a j k)) (h2 : mixf all ty (1 * a 0 0) (1 * a 1 0) (1 * v0)) (h2' : mixf all ty (1 * a 0 1) (1 * a 1 1) (1 * v1)) (h3 : mixf all tz (1 * v0) (1 * v1) (1 * r)) :
    let M := fun k => lerp (fade y) (lerp (fade x) (m 0 0 k) (m 1 0 k)) (lerp (fade x) (m 0 1 k) (m 1 1 k))
    let W := fun k => lerp (fade y) (lerp (fade x) (V 0 0 k) (V 1 0 k)) (lerp (fade x) (V 0 1 k) (V 1 1 k))
    Off r (lerp (fade z) (W 0) (W 1)) (lerp (fade z) (M 0) (M 1)) (5 * lerp (fade z) (M 0) (M 1) + 1 / 4 +
      (Ex' * (1 + 2 * mid y + 2 * mid z) + Ey * (1 + 2 * mid x + 2 * mid z) + Ez * (1 + 2 * mid x + 2 * mid y))) := by
  intro M W
  have x0 := hx.x0; have x1 := hx.x1; have y0 := hy.x0; have y1 := hy.x1; have z0 := hz.x0; have z1 := hz.x1
  have fx := fade_nonneg x0; have fx' := fade_le x1; have fy := fade_nonneg y0; have fy' := fade_le y1; have fz := fade_nonneg z0; have fz' := fade_le z1
  obtain ⟨X0, X1⟩ := eX; obtain ⟨Y0, Y1⟩ := eY; obtain ⟨Z0, Z1⟩ := eZ
  have Yb : ∀ j < 2, 0 ≤ Y j ∧ Y j ≤ 1 := by intro j hj; rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> first | (rw [Y0]; constructor <;> grind) | (rw [Y1]; constructor <;> grind)
  have Zb : ∀ k < 2, 0 ≤ Z k ∧ Z k ≤ 1 := by intro j hj; rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> first | (rw [Z0]; constructor <;> grind) | (rw [Z1]; constructor <;> grind)
  have mx : 0 ≤ mid x ∧ mid x ≤ 1 := by unfold mid; exact ⟨lerp_nonneg fx fx' x0 (by grind), lerp_most fx fx' x1 (by grind)⟩
  have my : 0 ≤ mid y ∧ mid y ≤ 1 := by unfold mid; exact ⟨lerp_nonneg fy fy' y0 (by grind), lerp_most fy fy' y1 (by grind)⟩
  have m0 : ∀ i < 2, ∀ j < 2, ∀ k < 2, 0 ≤ m i j k := fun i hi j hj k hk => (hq i hi j hj k hk).m0
  have E5 : ∀ {E D : Rat}, E ≤ 40 → 0 ≤ D → D ≤ 5 → E * D ≤ 200 := by
    intro E D h1 h2 h3
    have a := Rat.mul_le_mul_of_nonneg_right h1 h2; grind
  -- along x
  have L1 : ∀ j < 2, ∀ k < 2, Off (a j k) (lerp (fade x) (V 0 j k) (V 1 j k)) (lerp (fade x) (m 0 j k) (m 1 j k))
      (3 * lerp (fade x) (m 0 j k) (m 1 j k) + (Ex' * (1 + 2 * Y j + 2 * Z k) + 2 / 25)) := by
    intro j hj k hk
    have hs := S1 j hj k hk; have b1 := Yb j hj; have b2 := Zb k hk
    refine (stepOff .one (h1 j hj k hk) fx fx' ex0 (by grind) htx (hq 0 (by omega) j hj k hk) (hq 1 (by omega) j hj k hk) hs (by grind) (by grind) hEx).more Rat.le_refl ?_
    have : lerp (fade x) (1 / 100) (1 / 100) = 1 / 100 := by unfold lerp; grind
    rw [this]; grind
  -- along y
  have mm : ∀ j < 2, ∀ k < 2, 0 ≤ lerp (fade x) (m 0 j k) (m 1 j k) := fun j hj k hk => lerp_nonneg fx fx' (m0 0 (by omega) j hj k hk) (m0 1 (by omega) j hj k hk)
  have hsy : ∀ k < 2, lerp (fade x) (m 0 0 k) (m 1 0 k) + lerp (fade x) (m 0 1 k) (m 1 1 k) ≤ 1 + 2 * mid x + 2 * Z k := by
    intro k hk
    have a := lerp_mono fx fx' (S2 0 (by omega) k hk) (S2 1 (by omega) k hk)
    rw [X0, X1] at a; unfold mid; unfold lerp at *; grind
  have L2 : ∀ k < 2, ∀ v, mixf all ty (1 * a 0 k) (1 * a 1 k) (1 * v) → Off v (W k) (M k) (4 * M k + (Ex' * (1 + 2 * mid y + 2 * Z k) + Ey * (1 + 2 * mid x + 2 * Z k) + 3 / 20)) := by
    intro k hk v hv
    have hs := hsy k hk; have b2 := Zb k hk
    have c0 := E5 big.1 (D := 1 + 2 * Y 0 + 2 * Z k) (by have := Yb 0 (by omega); grind) (by have := Yb 0 (by omega); grind)
    have c1 := E5 big.1 (D := 1 + 2 * Y 1 + 2 * Z k) (by have := Yb 1 (by omega); grind) (by have := Yb 1 (by omega); grind)
    refine (stepOff .one hv fy fy' ey0 (by grind) hty (L1 0 (by omega) k hk) (L1 1 (by omega) k hk) hs (by grind) (by grind) hEy).more Rat.le_refl ?_
    have e : lerp (fade y) (Ex' * (1 + 2 * Y 0 + 2 * Z k) + 2 / 25) (Ex' * (1 + 2 * Y 1 + 2 * Z k) + 2 / 25) = Ex' * (1 + 2 * mid y + 2 * Z k) + 2 / 25 := by
      rw [Y0, Y1]; unfold mid lerp; grind
    rw [e]
    show (3 + 1) * M k + _ + _ + _ ≤ _
    grind
  -- along z
  have M0 : ∀ k < 2, 0 ≤ M k := fun k hk => lerp_nonneg fy fy' (mm 0 (by omega) k hk) (mm 1 (by omega) k hk)
  have hsz : M 0 + M 1 ≤ 1 + 2 * mid x + 2 * mid y := by
    have a := fun j hj => lerp_mono fx fx' (S3 0 (by omega) j hj) (S3 1 (by omega) j hj)
    have b := lerp_mono fy fy' (a 0 (by omega)) (a 1 (by omega))
    rw [X0, X1, Y0, Y1] at b
    have e1 : lerp (fade y) (lerp (fade x) (m 0 0 0 + m 0 0 1) (m 1 0 0 + m 1 0 1)) (lerp (fade x) (m 0 1 0 + m 0 1 1) (m 1 1 0 + m 1 1 1)) = M 0 + M 1 := by
      show _ = lerp (fade y) (lerp (fade x) (m 0 0 0) (m 1 0 0)) (lerp (fade x) (m 0 1 0) (m 1 1 0)) + lerp (fade y) (lerp (fade x) (m 0 0 1) (m 1 0 1)) (lerp (fade x) (m 0 1 1) (m 1 1 1))
      unfold lerp; grind
    have e2 : lerp (fade y) (lerp (fade x) (1 + 2 * x + 2 * y) (1 + 2 * (1 - x) + 2 * y)) (lerp (fade x) (1 + 2 * x + 2 * (1 - y)) (1 + 2 * (1 - x) + 2 * (1 - y))) = 1 + 2 * mid x + 2 * mid y := by
      unfold mid lerp; grind
    rw [e1, e2] at b; exact b
  have big2 : ∀ k < 2, 0 ≤ Z k ∧ Ex' * (1 + 2 * mid y + 2 * Z k) + Ey * (1 + 2 * mid x + 2 * Z k) + 3 / 20 ≤ 401 := by
    intro k hk
    have b2 := Zb k hk
    have := E5 big.1 (D := 1 + 2 * mid y + 2 * Z k) (by grind) (by grind); have := E5 big.2.1 (D := 1 + 2 * mid x + 2 * Z k) (by grind) (by grind)
    exact ⟨b2.1, by grind⟩
  have c0 := big2 0 (by omega); have c1 := big2 1 (by omega); have d0 := M0 0 (by omega); have d1 := M0 1 (by omega)
  refine (stepOff .one h3 fz fz' ez0 (by grind) htz (L2 0 (by omega) _ h2) (L2 1 (by omega) _ h2') hsz (by grind) (by grind) hEz).more Rat.le_refl ?_
  have e : lerp (fade z) (Ex' * (1 + 2 * mid y + 2 * Z 0) + Ey * (1 + 2 * mid x + 2 * Z 0) + 3 / 20) (Ex' * (1 + 2 * mid y + 2 * Z 1) + Ey * (1 + 2 * mid x + 2 * Z 1) + 3 / 20) =
      Ex' * (1 + 2 * mid y + 2 * mid z) + Ey * (1 + 2 * mid x + 2 * mid z) + 3 / 20 := by
    rw [Z0, Z1]; unfold mid lerp; grind
  rw [e]; grind

/-! ## The limit -/

theorem ways_top : (ways.all fun a => ways.all fun b => ways.all fun c =>
    Nat.ble (a.1 * (1000 + 2 * b.2.2 + 2 * c.2.2) + b.1 * (1000 + 2 * a.2.2 + 2 * c.2.2) + c.1 * (1000 + 2 * a.2.2 + 2 * b.2.2)) 11057000) = true := by decide +kernel

theorem way_mem {i : Nat} (h : i < 32) : way i ∈ ways := by
  unfold way
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by exact h)]
  exact List.getElem_mem _

theorem way_small : (ways.all fun a => Nat.ble a.1 4000 && Nat.ble a.2.1 4000) = true := by decide

theorem game_sum {i j k : Nat} {x y z : Rat} (hx : Part i x) (hy : Part j y) (hz : Part k z) :
    ((way i).1 : Rat) / 100 * (1 + 2 * mid y + 2 * mid z) + ((way j).1 : Rat) / 100 * (1 + 2 * mid x + 2 * mid z) + ((way k).1 : Rat) / 100 * (1 + 2 * mid x + 2 * mid y) ≤ 11057 / 100 := by
  have h := List.all_eq_true.1 ways_top _ (way_mem hx.lt)
  have h := List.all_eq_true.1 h _ (way_mem hy.lt)
  have h := Nat.le_of_ble_eq_true (List.all_eq_true.1 h _ (way_mem hz.lt))
  have a := hx.mid; have b := hy.mid; have c := hz.mid
  generalize way i = p at *; generalize way j = q at *; generalize way k = r at *
  have h : ((p.1 * (1000 + 2 * q.2.2 + 2 * r.2.2) + q.1 * (1000 + 2 * p.2.2 + 2 * r.2.2) + r.1 * (1000 + 2 * p.2.2 + 2 * q.2.2) : Nat) : Rat) ≤ (11057000 : Nat) := by exact_mod_cast h
  push_cast at h
  have pos : ∀ n : Nat, (0 : Rat) ≤ (n : Rat) / 100 := by
    intro n
    have : (0 : Rat) ≤ n := by exact_mod_cast Nat.zero_le n
    grind
  have h1 := Rat.mul_le_mul_of_nonneg_left (show 1 + 2 * mid y + 2 * mid z ≤ 1 + 2 * ((q.2.2 : Rat) / 1000) + 2 * ((r.2.2 : Rat) / 1000) by grind) (pos p.1)
  have h2 := Rat.mul_le_mul_of_nonneg_left (show 1 + 2 * mid x + 2 * mid z ≤ 1 + 2 * ((p.2.2 : Rat) / 1000) + 2 * ((r.2.2 : Rat) / 1000) by grind) (pos q.1)
  have h3 := Rat.mul_le_mul_of_nonneg_left (show 1 + 2 * mid x + 2 * mid y ≤ 1 + 2 * ((p.2.2 : Rat) / 1000) + 2 * ((q.2.2 : Rat) / 1000) by grind) (pos r.1)
  have n : ((11057000 : Nat) : Rat) = 11057000 := rfl
  grind

def gameMost : Rat := 117

/-- **Rounding in `samplePerlinf`** changes a noise of amplitude 1 by at most 117 units of 2^-24, for a place `x y z` in a lattice cell -/
theorem game_off {g : Corners} (hg : ∀ i j k, (g i j k).Two) {x y z r : Rat} (x0 : 0 ≤ x) (x1 : x ≤ 1) (y0 : 0 ≤ y) (y1 : y ≤ 1) (z0 : 0 ≤ z) (z1 : z ≤ 1)
    (h : cellNoise all g x y z r) : ab (r - noise g x y z) ≤ gameMost * u := by
  obtain ⟨i, hx⟩ := partOf x0 x1; obtain ⟨j, hy⟩ := partOf y0 y1; obtain ⟨k, hz⟩ := partOf z0 z1
  obtain ⟨tx, h1, ty, h2, tz, h3, x', h4, y', h5, v0, ⟨q0, k0, q1, k1, a0, a0', q2, k2, q3, k3, a1, a1', hv0⟩, z', h6, v1, ⟨q4, k4, q5, k5, b0, b0', q6, k6, q7, k7, b1, b1', hv1⟩, h7⟩ := h
  obtain ⟨ex, ex0, ex1, hex, hex'⟩ := hx.game _ h1; obtain ⟨ey, ey0, ey1, hey, hey'⟩ := hy.game _ h2; obtain ⟨ez, ez0, ez1, hez, hez'⟩ := hz.game _ h3
  have dx := Dist.refl x0 x1; have dy := Dist.refl y0 y1; have dz := Dist.refl z0 z1
  have dx' := Dist.sub x0 x1 h4; have dy' := Dist.sub y0 y1 h5; have dz' := Dist.sub z0 z1 h6
  have ax : ab x = x := ab_of_nonneg x0; have ay : ab y = y := ab_of_nonneg y0; have az : ab z = z := ab_of_nonneg z0
  have ax' : ab (x - 1) = 1 - x := by rw [ab_of_nonpos (by grind)]; grind
  have ay' : ab (y - 1) = 1 - y := by rw [ab_of_nonpos (by grind)]; grind
  have az' : ab (z - 1) = 1 - z := by rw [ab_of_nonpos (by grind)]; grind
  have o0 := dot_off (hg 0 0 0) dx dy dz k0; have o1 := dot_off (hg 1 0 0) dx' dy dz k1; have o2 := dot_off (hg 0 1 0) dx dy' dz k2; have o3 := dot_off (hg 1 1 0) dx' dy' dz k3
  have o4 := dot_off (hg 0 0 1) dx dy dz' k4; have o5 := dot_off (hg 1 0 1) dx' dy dz' k5; have o6 := dot_off (hg 0 1 1) dx dy' dz' k6; have o7 := dot_off (hg 1 1 1) dx' dy' dz' k7
  simp only [ax, ay, az, ax', ay', az'] at o0 o1 o2 o3 o4 o5 o6 o7
  let c := fun (a b : Rat) (n : Nat) => if n = 0 then a else b
  have small : ∀ {i : Nat}, i < 32 → ((way i).1 : Rat) / 100 ≤ 40 := by
    intro i hi
    have h := List.all_eq_true.1 way_small _ (way_mem hi)
    rw [Bool.and_eq_true] at h
    have : ((way i).1 : Rat) ≤ (4000 : Nat) := by exact_mod_cast Nat.le_of_ble_eq_true h.1
    have n : ((4000 : Nat) : Rat) = 4000 := rfl
    grind
  have main := three_levels (X := c x (1 - x)) (Y := c y (1 - y)) (Z := c z (1 - z)) (q := fun i j k => c (c (c q0 q4 k) (c q2 q6 k) j) (c (c q1 q5 k) (c q3 q7 k) j) i)
    (V := fun i j k => (g i j k).dot (c x (x - 1) i) (c y (y - 1) j) (c z (z - 1) k)) (m := fun i j k => two (c x (1 - x) i) (c y (1 - y) j) (c z (1 - z) k))
    (a := fun j k => c (c a0 b0 k) (c a1 b1 k) j) hx hy hz ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ex0 ex1 hex hex' ey0 ey1 hey hey' ez0 ez1 hez hez' ⟨small hx.lt, small hy.lt, small hz.lt⟩
    (by
      intro i hi j hj k hk
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> assumption)
    (by
      have y' : 0 ≤ 1 - y := by grind
      have z' : 0 ≤ 1 - z := by grind
      intro j hj k hk
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> exact two_sides x0 x1 ‹_› ‹_›)
    (by
      have x' : 0 ≤ 1 - x := by grind
      have z' : 0 ≤ 1 - z := by grind
      have s : ∀ {a c : Rat}, 0 ≤ a → 0 ≤ c → two a y c + two a (1 - y) c ≤ 1 + 2 * a + 2 * c := fun ha hc => by rw [two_swap1, two_swap1 _ (1 - y)]; exact two_sides y0 y1 ha hc
      intro j hj k hk
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> exact s ‹_› ‹_›)
    (by
      have x' : 0 ≤ 1 - x := by grind
      have y' : 0 ≤ 1 - y := by grind
      have s : ∀ {a c : Rat}, 0 ≤ a → 0 ≤ c → two a c z + two a c (1 - z) ≤ 1 + 2 * a + 2 * c := fun {a c} ha hc => by
        rw [two_swap2, two_swap2 _ _ (1 - z), two_swap1, two_swap1 _ (1 - z)]; exact two_sides z0 z1 ha hc
      intro j hj k hk
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> exact s ‹_› ‹_›)
    (by
      intro j hj k hk
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> (simp only [Rat.one_mul]; assumption))
    (by simp only [Rat.one_mul]; exact hv0) (by simp only [Rat.one_mul]; exact hv1) (by simp only [Rat.one_mul]; exact h7)
  have m1 := high_le x0 x1 y0 y1 z0 z1
  have m2 := game_sum hx hy hz
  have m3 := main.off
  refine Rat.le_trans m3 (Rat.mul_le_mul_of_nonneg_right ?_ (Rat.le_of_lt u_pos))
  have add : ∀ {a b c d : Rat}, a ≤ b → c ≤ d → a + c ≤ b + d := by intros; grind
  refine Rat.le_trans (add (add (Rat.mul_le_mul_of_nonneg_left (show _ ≤ perlinMax from m1) (by decide)) Rat.le_refl) m2) ?_
  unfold perlinMax gameMost; decide +kernel

end MeasureProof
