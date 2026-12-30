import MeasureProof.Perlin

/-! # The lattice points in tile.c

On a plane, a noise only needs three numbers for every lattice point: `planes` in fast.c makes a table of them for each gradient, with the amplitude in
it, and tile.c adds up the ones of the points above and below the plane. `node_off` says how exact they are and `corner_off` how exact the plane is. -/

namespace MeasureProof

/-- the plane `a x + b z + c` -/
structure Flat where
  a : Rat
  b : Rat
  c : Rat

section
variable {m : Type → Type} [Monad m] (A : Arith m)

/-- `t` in `planes`: `d * d * d * (d * (d * 6 - 15) + 10)`, with doubles -/
def fadeDouble (d : Rat) : m Rat := do
  let a ← A.mul2 (← A.mul2 d d) d
  let b ← A.sub2 (← A.mul2 d 6) 15
  let c ← A.add2 (← A.mul2 d b) 10
  A.mul2 a c

/-- `g0[h]` in `planes`, for a gradient `g` below the plane, and `g1[h]` for one above it. `d` is the height of the plane. A product with a part of
a gradient is exact, that is 1, -1 or 0 -/
def planeLow (amp d : Rat) (g : Vec) : m Flat := do
  let t ← fadeDouble A d
  let a ← A.mul2 amp (← A.sub2 1 t)
  return ⟨← A.float (a * g.x), ← A.float (a * g.z), ← A.float (← A.mul2 (a * g.y) d)⟩
def planeHigh (amp d : Rat) (g : Vec) : m Flat := do
  let t ← fadeDouble A d
  let b ← A.mul2 amp t
  return ⟨← A.float (b * g.x), ← A.float (b * g.z), ← A.float (← A.mul2 (b * g.y) (← A.sub2 d 1))⟩

/-- `nd` in `add_cells`: the sum of two of them -/
def addFlat (p q : Flat) : m Flat := do return ⟨← A.add p.a q.a, ← A.add p.b q.b, ← A.add p.c q.c⟩

/-- `c[0][0] * x + c[0][1] * z + c[0][2]` -/
def onPlane (n : Flat) (x z : Rat) : m Rat := do A.add (← A.add (← A.mul n.a x) (← A.mul n.b z)) n.c
end

/-! ## The table -/

/-- 2^-53 -/
def u2 : Rat := 1 / 9007199254740992
theorem u2_u : u2 * 536870912 = u := by decide +kernel
theorem u2_pos : 0 < u2 := by decide +kernel

theorem near2 {x r b : Rat} (h : Rounds2 x r) (hb : ab x ≤ b) : ab (r - x) ≤ (b + 1) * u2 := by
  unfold Rounds2 at h; unfold u2; grind

theorem near2_mul {a b A B ea eb ma mb r : Rat} (h : Rounds2 (a * b) r) (ha : ab (a - A) ≤ ea * u2) (hb : ab (b - B) ≤ eb * u2) (hA : ab A ≤ ma) (hB : ab B ≤ mb)
    (ea1 : ea ≤ 1000) (eb1 : eb ≤ 1000) (ma1 : ma ≤ 20) (mb1 : mb ≤ 20) : ab (r - A * B) ≤ (ma * eb + mb * ea + ma * mb + 101 / 100) * u2 := by
  have U := u2_pos
  have ea0 := Rat.le_trans (ab_nonneg _) ha; have eb0 := Rat.le_trans (ab_nonneg _) hb; have ma0 := Rat.le_trans (ab_nonneg _) hA; have mb0 := Rat.le_trans (ab_nonneg _) hB
  have t1 := ab_mul_le hA hb; have t2 := ab_mul_le ha hB; have t3 := ab_mul_le ha hb
  have t4 : ea * u2 * (eb * u2) ≤ 1000 * u2 * (1000 * u2) := mul_le ea0 (by unfold u2; decide +kernel) (Rat.mul_le_mul_of_nonneg_right ea1 (Rat.le_of_lt U)) (Rat.mul_le_mul_of_nonneg_right eb1 (Rat.le_of_lt U))
  have e : a * b = A * B + (A * (b - B) + (a - A) * B + (a - A) * (b - B)) := by grind
  have s1 := ab_add (A * (b - B) + (a - A) * B) ((a - A) * (b - B)); have s2 := ab_add (A * (b - B)) ((a - A) * B)
  have h1 : ab (a * b - A * B) ≤ (ma * eb + mb * ea) * u2 + 1000 * u2 * (1000 * u2) := by
    rw [show a * b - A * B = A * (b - B) + (a - A) * B + (a - A) * (b - B) by grind]; grind
  have h2 := ab_mul_le hA hB
  have small : (ma * eb + mb * ea) * u2 ≤ 40000 * u2 := by
    have := mul_le ma0 (show (0 : Rat) ≤ 1000 by decide) ma1 eb1; have := mul_le mb0 (show (0 : Rat) ≤ 1000 by decide) mb1 ea1
    exact Rat.mul_le_mul_of_nonneg_right (by grind) (Rat.le_of_lt U)
  have h3 : ab (a * b) ≤ ma * mb + 1 / 1000 := by
    have := ab_add (A * B) (a * b - A * B); rw [show A * B + (a * b - A * B) = a * b by grind] at this
    have : 40000 * u2 + 1000 * u2 * (1000 * u2) ≤ 1 / 1000 := by decide +kernel
    grind
  have h4 := near2 h h3
  have h5 := ab_via r (a * b) (A * B)
  have : 1000 * u2 * (1000 * u2) ≤ 1 / 1000 * u2 := by decide +kernel
  grind

theorem near2_add {x r X e b : Rat} (h : Rounds2 x r) (hx : ab (x - X) ≤ e * u2) (hX : ab X ≤ b) (he : e ≤ 1000) : ab (r - X) ≤ (e + b + 101 / 100) * u2 := by
  have h1 := ab_add X (x - X); rw [show X + (x - X) = x by grind] at h1
  have h2 := near2 h (b := b + 1 / 1000) (by
    have : e * u2 ≤ 1000 * u2 := Rat.mul_le_mul_of_nonneg_right he (Rat.le_of_lt u2_pos)
    have : 1000 * u2 ≤ 1 / 1000 := by decide +kernel
    grind)
  have := ab_via r x X; have := u2_pos; grind

theorem self_off (x : Rat) : ab (x - x) ≤ 0 * u2 := by rw [show x - x = 0 by grind, ab_zero, Rat.zero_mul]; exact Rat.le_refl

theorem fadeDouble_off {d t : Rat} (d0 : 0 ≤ d) (d1 : d ≤ 1) (h : fadeDouble all d t) : ab (t - fade d) ≤ 120 * u2 := by
  obtain ⟨a0, h0, a, h1, b0, h2, b, h3, c0, h4, c, h5, h6⟩ := h
  have ad : ab d ≤ 1 := by rw [ab_of_nonneg d0]; exact d1
  have dd := ab_mul_le ad ad; have ddd := ab_mul_le dd ad
  have k0 := near2_mul h0.1 (self_off d) (self_off d) ad ad (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have k1 := near2_mul h1.1 k0 (self_off d) dd ad (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have k2 := near2_mul h2.1 (self_off d) (self_off 6) ad (show ab 6 ≤ 6 by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have q : ab (d * 6 - 15) ≤ 15 := by rw [ab_le]; constructor <;> grind
  have k3 := near2_add (X := d * 6 - 15) h3 (by rw [show b0 - 15 - (d * 6 - 15) = b0 - d * 6 by grind]; exact k2) q (by decide +kernel)
  have k4 := near2_mul h4.1 (self_off d) k3 ad q (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have q2 : ab (d * (d * 6 - 15) + 10) ≤ 10 := by
    have := Rat.mul_nonneg d0 (show 0 ≤ 15 - d * 6 by grind)
    have : d * (15 - d * 6) ≤ 10 := by have := Rat.mul_nonneg (show 0 ≤ 1 - d by grind) (show 0 ≤ 9 - 6 * d by grind); grind
    rw [ab_le]; constructor <;> grind
  have k5 := near2_add (X := d * (d * 6 - 15) + 10) h5.1 (by rw [show c0 + 10 - (d * (d * 6 - 15) + 10) = c0 - d * (d * 6 - 15) by grind]; exact k4) q2 (by decide +kernel)
  have k6 := near2_mul h6.1 k1 k5 ddd q2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Rat.le_trans k6 (Rat.mul_le_mul_of_nonneg_right (by decide +kernel) (Rat.le_of_lt u2_pos))

/-- a number `w` with the amplitude, as an entry of the table -/
theorem entry_off {s w W g a : Rat} (hs : Scale s) (h : Rounds2 (s * w) a) (hw : ab (w - W) ≤ 150 * u2) (hW : ab W ≤ 1) (hg : ab g ≤ 1) :
    ab (a * g / s - W * g) ≤ 160 * u2 := by
  have s0 := hs.pos
  have a1 := ab_add W (w - W); rw [show W + (w - W) = w by grind] at a1
  have t : 150 * u2 ≤ 1 / 100 := by decide +kernel
  have a2 : ab (s * w) ≤ s * (101 / 100) := by
    rw [ab_mul_nonneg (Rat.le_of_lt s0)]; exact Rat.mul_le_mul_of_nonneg_left (by grind) (Rat.le_of_lt s0)
  have a3 := near2 h a2
  have e : a * g / s - W * g = ((a - s * w) / s + (w - W)) * g := by
    have : s * w / s = w := by rw [Rat.mul_comm]; exact Rat.mul_div_cancel (by grind)
    rw [show (a - s * w) / s = a / s - s * w / s by rw [Rat.div_def, Rat.div_def, Rat.div_def]; grind, this, Rat.div_def, Rat.div_def]; grind
  have a4 : ab ((a - s * w) / s) ≤ 4 * u2 := by
    refine le_of_mul_le s0 ?_
    rw [← ab_mul_nonneg (Rat.le_of_lt s0), show s * ((a - s * w) / s) = a - s * w by rw [Rat.mul_comm]; exact Rat.div_mul_cancel (by grind)]
    have := u2_pos; have := Rat.mul_le_mul_of_nonneg_right hs.lo (Rat.le_of_lt u2_pos); grind
  have a5 := ab_add ((a - s * w) / s) (w - W)
  rw [e]
  have a6 := ab_mul_le (show ab ((a - s * w) / s + (w - W)) ≤ 160 * u2 by have := u2_pos; grind) hg
  grind

/-- and as a float: `W * X` is what it should be, `v` is near to it as a double -/
theorem float_off {s v W r : Rat} (hs : Scale s) (h : Rounds v r) (hv : ab (v / s - W) ≤ 500 * u2) (hW : ab W ≤ 1) : ab (r / s - W) ≤ (ab W + 1 / 1000) * u := by
  have s0 := hs.pos
  have ev : s * (v / s) = v := by have := Rat.div_mul_cancel (a := v) (b := s) (by grind); grind
  have a1 := ab_add W (v / s - W); rw [show W + (v / s - W) = v / s by grind] at a1
  have small : 500 * u2 ≤ 1 / 100000 * u := by decide +kernel
  have small2 : u * (1 / 100000 * u) + 2 * speck + 1 / 100000 * u ≤ 1 / 1000 * u := by decide +kernel
  have t : 1 / 100000 * u ≤ 1 := by decide +kernel
  have a2 := part_scaled (x := v / s) hs (Or.inr (by rw [ev]; exact h)) (by grind)
  have a3 := ab_via (r / s) (v / s) W
  have a4 := Rat.mul_le_mul_of_nonneg_left (show ab (v / s) ≤ ab W + 1 / 100000 * u by grind) (Rat.le_of_lt u_pos)
  grind

/-- what the gradients `g` and `h` below and above the plane at height `d` give, and the most of that without signs -/
def flat (d : Rat) (g h : Vec) : Flat := ⟨lerp (fade d) g.x h.x, lerp (fade d) g.z h.z, lerp (fade d) (g.y * d) (h.y * (d - 1))⟩
def flatAb (d : Rat) (g h : Vec) : Flat := ⟨lerp (fade d) (ab g.x) (ab h.x), lerp (fade d) (ab g.z) (ab h.z), lerp (fade d) (ab g.y * d) (ab h.y * (1 - d))⟩

theorem Vec.Two.le {g : Vec} (h : g.Two) : ab g.x ≤ 1 ∧ ab g.y ≤ 1 ∧ ab g.z ≤ 1 := by
  have z : ab (0 : Rat) = 0 := ab_zero
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> (try rw [h1]) <;> (try rw [h2]) <;> (try rw [h3]) <;> refine ⟨?_, ?_, ?_⟩ <;> (try rw [z]) <;> grind

/-- the values of a table are near `W`: at most `ab W` units, and a bit -/
structure Entry (s : Rat) (p : Flat) (a b c : Rat) : Prop where
  a : ab (p.a / s - a) ≤ (ab a + 1 / 1000) * u
  b : ab (p.b / s - b) ≤ (ab b + 1 / 1000) * u
  c : ab (p.c / s - c) ≤ (ab c + 1 / 1000) * u

theorem unit_le {a b : Rat} (ha : ab a ≤ 1) (hb : ab b ≤ 1) : ab (a * b) ≤ 1 := by have := ab_mul_le ha hb; grind

/-- the constant part, which has one more product -/
theorem height_off {s v W d D' D r : Rat} (hs : Scale s) (h : Rounds2 (v * d) r) (hv : ab (v / s - W) ≤ 160 * u2) (hW : ab W ≤ 1) (hd : ab (d - D) ≤ 3 * u2) (hD : ab D ≤ 1) (_ : D' = D) :
    ab (r / s - W * D) ≤ 500 * u2 := by
  have s0 := hs.pos
  have ev : s * (v / s) = v := by have := Rat.div_mul_cancel (a := v) (b := s) (by grind); grind
  have er : s * (r / s) = r := by have := Rat.div_mul_cancel (a := r) (b := s) (by grind); grind
  have U := u2_pos
  have small : 160 * u2 ≤ 1 / 100 := by decide +kernel
  have t1 := ab_mul_le hW hd; have t2 := ab_mul_le hv hD; have t3 := ab_mul_le hv hd
  have t4 : 160 * u2 * (3 * u2) ≤ 1 / 100 * u2 := by decide +kernel
  have s1 := ab_add (W * (d - D) + (v / s - W) * D) ((v / s - W) * (d - D)); have s2 := ab_add (W * (d - D)) ((v / s - W) * D)
  have e1 : ab (v / s * d - W * D) ≤ 164 * u2 := by rw [show v / s * d - W * D = W * (d - D) + (v / s - W) * D + (v / s - W) * (d - D) by grind]; grind
  have e2 : ab (v / s * d) ≤ 2 := by
    have := ab_add (W * D) (v / s * d - W * D); rw [show W * D + (v / s * d - W * D) = v / s * d by grind] at this
    have := unit_le hW hD; have : 164 * u2 ≤ 1 := by decide +kernel
    grind
  have e3 : ab (r - v * d) ≤ s * (4 * u2) := by
    have := near2 h (b := s * 2) (by rw [show v * d = s * (v / s * d) by grind, ab_mul_nonneg (Rat.le_of_lt s0)]; exact Rat.mul_le_mul_of_nonneg_left e2 (Rat.le_of_lt s0))
    have := Rat.mul_le_mul_of_nonneg_right hs.lo (Rat.le_of_lt U); grind
  have e4 : ab (r / s - v / s * d) ≤ 4 * u2 := by
    refine le_of_mul_le s0 ?_
    rw [← ab_mul_nonneg (Rat.le_of_lt s0), show s * (r / s - v / s * d) = r - v * d by grind]; exact e3
  have := ab_via (r / s) (v / s * d) (W * D); grind

theorem low_off {s d : Rat} (hs : Scale s) (d0 : 0 ≤ d) (d1 : d ≤ 1) {g : Vec} (hg : g.Two) {p : Flat} (h : planeLow all s d g p) :
    Entry s p ((1 - fade d) * g.x) ((1 - fade d) * g.z) ((1 - fade d) * (g.y * d)) := by
  obtain ⟨t, h1, w, h2, a, h3, x, h4, z, h5, y', h6, y, h7, rfl⟩ := h
  have f0 := fade_nonneg d0; have f1 := fade_le d1; have G := hg.le
  have U := u2_pos
  have w1 := fadeDouble_off d0 d1 h1
  have F : ab (1 - fade d) ≤ 1 := by rw [ab_le]; constructor <;> grind
  have w2 := near2_add (X := 1 - fade d) h2 (by rw [show 1 - t - (1 - fade d) = -(t - fade d) by grind, ab_neg]; exact w1) F (by decide +kernel)
  have w3 : ab (w - (1 - fade d)) ≤ 150 * u2 := by grind
  have ad : ab d ≤ 1 := by rw [ab_of_nonneg d0]; exact d1
  have E := fun {q : Rat} (hq : ab q ≤ 1) => entry_off hs h3.1 w3 F hq
  have big : 160 * u2 ≤ 500 * u2 := by decide +kernel
  exact ⟨float_off hs h4.1 (Rat.le_trans (E G.1) big) (unit_le F G.1), float_off hs h5.1 (Rat.le_trans (E G.2.2) big) (unit_le F G.2.2),
    float_off hs h7.1 (by rw [← Rat.mul_assoc]; exact height_off hs h6.1 (E G.2.1) (unit_le F G.2.1) (Rat.le_trans (self_off d) (by decide +kernel)) ad rfl)
      (by rw [← Rat.mul_assoc]; exact unit_le (unit_le F G.2.1) ad)⟩

theorem high_off {s d : Rat} (hs : Scale s) (d0 : 0 ≤ d) (d1 : d ≤ 1) {g : Vec} (hg : g.Two) {p : Flat} (h : planeHigh all s d g p) :
    Entry s p (fade d * g.x) (fade d * g.z) (fade d * (g.y * (d - 1))) := by
  obtain ⟨t, h1, a, h3, x, h4, z, h5, e, h8, y', h6, y, h7, rfl⟩ := h
  have f0 := fade_nonneg d0; have f1 := fade_le d1; have G := hg.le
  have U := u2_pos
  have w1 := fadeDouble_off d0 d1 h1
  have F : ab (fade d) ≤ 1 := by rw [ab_of_nonneg f0]; exact f1
  have w3 : ab (t - fade d) ≤ 150 * u2 := by grind
  have ad : ab (d - 1) ≤ 1 := by rw [ab_le]; constructor <;> grind
  have de := near2 h8 ad
  have E := fun {q : Rat} (hq : ab q ≤ 1) => entry_off hs h3.1 w3 F hq
  have big : 160 * u2 ≤ 500 * u2 := by decide +kernel
  exact ⟨float_off hs h4.1 (Rat.le_trans (E G.1) big) (unit_le F G.1), float_off hs h5.1 (Rat.le_trans (E G.2.2) big) (unit_le F G.2.2),
    float_off hs h7.1 (by rw [← Rat.mul_assoc]; exact height_off hs h6.1 (E G.2.1) (unit_le F G.2.1) (Rat.le_trans de (by decide +kernel)) ad rfl)
      (by rw [← Rat.mul_assoc]; exact unit_le (unit_le F G.2.1) ad)⟩

/-- the sum of two entries -/
theorem add_off {s p q P Q r m : Rat} (hs : Scale s) (h : Sum p q r) (hp : ab (p / s - P) ≤ (ab P + 1 / 1000) * u) (hq : ab (q / s - Q) ≤ (ab Q + 1 / 1000) * u)
    (hm : ab P + ab Q ≤ m) (m1 : m ≤ 2) : ab (r / s - (P + Q)) ≤ (2 * m + 1 / 100) * u := by
  have s0 := hs.pos
  have hs' : ∀ x : Rat, s * (x / s) = x := fun x => by have := Rat.div_mul_cancel (a := x) (b := s) (by grind); grind
  have e : p + q = s * (p / s + q / s) := by have := hs' p; have := hs' q; grind
  have a1 := ab_add P Q; have a2 := ab_add (p / s - P) (q / s - Q)
  have a3 : ab (p / s + q / s - (P + Q)) ≤ (m + 1 / 500) * u := by
    rw [show p / s + q / s - (P + Q) = p / s - P + (q / s - Q) by grind]
    have := Rat.mul_le_mul_of_nonneg_right hm (Rat.le_of_lt u_pos); grind
  have a4 := ab_add (P + Q) (p / s + q / s - (P + Q)); rw [show P + Q + (p / s + q / s - (P + Q)) = p / s + q / s by grind] at a4
  have m0 : 0 ≤ m := by have := ab_nonneg P; have := ab_nonneg Q; grind
  have a5 : (m + 1 / 500) * u ≤ 1 / 1000 := by rw [u_val]; grind
  have a6 := part_scaled (x := p / s + q / s) hs (Or.inr (by rw [← e]; exact h.near)) (by grind)
  have a7 := Rat.mul_le_mul_of_nonneg_left (show ab (p / s + q / s) ≤ m + 1 / 1000 by grind) (Rat.le_of_lt u_pos)
  have a8 := ab_via (r / s) (p / s + q / s) (P + Q)
  have : 2 * speck ≤ 1 / 1000 * u := by decide +kernel
  have := u_pos
  grind

/-- **A lattice point**: what tile.c has for the two gradients below and above it -/
theorem node_off {s d : Rat} (hs : Scale s) (d0 : 0 ≤ d) (d1 : d ≤ 1) {g h : Vec} (hg : g.Two) (hh : h.Two) {p q n : Flat} (h1 : planeLow all s d g p) (h2 : planeHigh all s d h q)
    (h3 : addFlat all p q n) :
    ab (n.a / s - (flat d g h).a) ≤ (2 * (flatAb d g h).a + 1 / 100) * u ∧ ab (n.b / s - (flat d g h).b) ≤ (2 * (flatAb d g h).b + 1 / 100) * u ∧
    ab (n.c / s - (flat d g h).c) ≤ (2 * (flatAb d g h).c + 1 / 100) * u := by
  obtain ⟨a, k1, b, k2, c, k3, rfl⟩ := h3
  have f0 := fade_nonneg d0; have f1 := fade_le d1
  have l := low_off hs d0 d1 hg h1; have r := high_off hs d0 d1 hh h2
  have n0 : 0 ≤ 1 - fade d := by grind
  have gg := hg.le; have hh := hh.le
  have ad : ab d = d := ab_of_nonneg d0
  have ad' : ab (d - 1) = 1 - d := by rw [ab_of_nonpos (by grind)]; grind
  have e : ∀ P Q : Rat, lerp (fade d) P Q = (1 - fade d) * P + fade d * Q := fun P Q => lerp_eq _ _ _
  have two : ∀ {P Q : Rat}, P ≤ 1 → Q ≤ 1 → lerp (fade d) P Q ≤ 2 := fun h1 h2 => Rat.le_trans (lerp_most f0 f1 h1 h2) (by decide +kernel)
  have dot : ∀ {P e : Rat}, ab P ≤ 1 → 0 ≤ e → e ≤ 1 → ab P * e ≤ 1 := fun {P e} h1 h2 h3 => by have := mul_le (ab_nonneg P) (show (0 : Rat) ≤ 1 by decide +kernel) h1 h3; grind
  refine ⟨?_, ?_, ?_⟩
  · unfold flat flatAb; dsimp only; rw [e]
    exact add_off hs k1 l.a r.a (by rw [ab_mul_nonneg n0, ab_mul_nonneg f0, e]; exact Rat.le_refl) (two gg.1 hh.1)
  · unfold flat flatAb; dsimp only; rw [e]
    exact add_off hs k2 l.b r.b (by rw [ab_mul_nonneg n0, ab_mul_nonneg f0, e]; exact Rat.le_refl) (two gg.2.2 hh.2.2)
  · unfold flat flatAb; dsimp only; rw [e]
    exact add_off hs k3 l.c r.c (by rw [ab_mul_nonneg n0, ab_mul_nonneg f0, ab_mul, ab_mul, ad, ad', e]; exact Rat.le_refl) (two (dot gg.2.1 d0 d1) (dot hh.2.1 (by grind) (by grind)))

end MeasureProof
