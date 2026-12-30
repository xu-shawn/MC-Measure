import MeasureProof.Nodes

/-! # Rounding in `add_cells`

`cells_off`: what `add_cells` in tile.c adds for an octave is at most 34 units of 2^-24 of the amplitude off. -/

namespace MeasureProof

section
variable {m : Type → Type} [Monad m] (A : Arith m)

/-- one cell in `add_cells`: `x` and `z` are the place in the lattice cell, and `n i k` is the lattice point that is `i` further along x and `k` along z -/
def cellOf (n : Nat → Nat → Flat) (x z : Rat) : m Rat := do
  let x1 ← A.sub x 1
  let z1 ← A.sub z 1
  let a ← FADE A x
  let d ← FADE A z
  let v0 ← mixf A a (← onPlane A (n 0 0) x z) (← onPlane A (n 1 0) x1 z)
  let v1 ← mixf A a (← onPlane A (n 0 1) x z1) (← onPlane A (n 1 1) x1 z1)
  mixf A d v0 v1
end

/-! ## A noise as planes -/

theorem lerp_swap (s t a b c d : Rat) : lerp s (lerp t a b) (lerp t c d) = lerp t (lerp s a c) (lerp s b d) := by unfold lerp; grind

def Flat.at (f : Flat) (x z : Rat) : Rat := f.a * x + f.b * z + f.c

theorem flat_at (d x z : Rat) (g h : Vec) : lerp (fade d) (g.dot x d z) (h.dot x (d - 1) z) = (flat d g h).at x z := by
  unfold Vec.dot flat Flat.at lerp; grind

/-- a noise from the planes of the four lattice points around it -/
def onFlat (f : Nat → Nat → Flat) (x z : Rat) : Rat :=
  lerp (fade z) (lerp (fade x) ((f 0 0).at x z) ((f 1 0).at (x - 1) z)) (lerp (fade x) ((f 0 1).at x (z - 1)) ((f 1 1).at (x - 1) (z - 1)))

/-- the planes of a lattice cell -/
def flats (g : Corners) (d : Rat) : Nat → Nat → Flat := fun i k => flat d (g i 0 k) (g i 1 k)

theorem noise_flat (g : Corners) (x d z : Rat) : noise g x d z = onFlat (flats g d) x z := by
  unfold noise onFlat flats
  rw [← flat_at, ← flat_at, ← flat_at, ← flat_at, lerp_swap (fade x), lerp_swap (fade x)]

/-! ## One lattice point -/

/-- the most that a lattice point gives, at the distances `X` and `Z` and the height `d` -/
def corner (d X Z : Rat) : Rat := lerp (fade d) (two X d Z) (two X (1 - d) Z)

theorem two_part {g : Vec} (hg : g.Two) {X Y Z : Rat} (_ : 0 ≤ X) (_ : 0 ≤ Y) (_ : 0 ≤ Z) : ab g.x * X + ab g.y * Y + ab g.z * Z ≤ two X Y Z := by
  have t := two_ge X Y Z
  have z : ab (0 : Rat) = 0 := ab_zero
  rcases hg with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> rw [h1, h2, h3] <;> (try rw [z]) <;> grind

theorem corner_ge {d : Rat} (d0 : 0 ≤ d) (d1 : d ≤ 1) {g h : Vec} (hg : g.Two) (hh : h.Two) {X Z : Rat} (X0 : 0 ≤ X) (Z0 : 0 ≤ Z) :
    (flatAb d g h).a * X + (flatAb d g h).b * Z + (flatAb d g h).c ≤ corner d X Z := by
  have := lerp_mono (fade_nonneg d0) (fade_le d1) (two_part hg X0 d0 Z0) (two_part hh X0 (show 0 ≤ 1 - d by grind) Z0)
  unfold corner flatAb; refine Rat.le_trans ?_ this; dsimp only; unfold lerp; grind

theorem flatAb_ge {d : Rat} (d0 : 0 ≤ d) (d1 : d ≤ 1) (g h : Vec) : ab (flat d g h).a ≤ (flatAb d g h).a ∧ ab (flat d g h).b ≤ (flatAb d g h).b ∧ ab (flat d g h).c ≤ (flatAb d g h).c := by
  have f0 := fade_nonneg d0; have f1 := fade_le d1
  unfold flat flatAb
  exact ⟨ab_lerp f0 f1 Rat.le_refl Rat.le_refl, ab_lerp f0 f1 Rat.le_refl Rat.le_refl,
    ab_lerp f0 f1 (by rw [ab_mul, ab_of_nonneg d0]; exact Rat.le_refl) (by rw [ab_mul, ab_of_nonpos (show d - 1 ≤ 0 by grind), show -(d - 1) = 1 - d by grind]; exact Rat.le_refl)⟩

theorem flatAb_le {d : Rat} (d0 : 0 ≤ d) (d1 : d ≤ 1) {g h : Vec} (hg : g.Two) (hh : h.Two) :
    (0 ≤ (flatAb d g h).a ∧ (flatAb d g h).a ≤ 1) ∧ (0 ≤ (flatAb d g h).b ∧ (flatAb d g h).b ≤ 1) ∧ (0 ≤ (flatAb d g h).c ∧ (flatAb d g h).c ≤ 1) := by
  have f0 := fade_nonneg d0; have f1 := fade_le d1; have G := hg.le; have H := hh.le; have n := ab_nonneg
  have p : ∀ {a e : Rat}, 0 ≤ a → a ≤ 1 → 0 ≤ e → e ≤ 1 → 0 ≤ a * e ∧ a * e ≤ 1 := fun h1 h2 h3 h4 =>
    ⟨Rat.mul_nonneg h1 h3, by have := mul_le h1 (show (0 : Rat) ≤ 1 by decide +kernel) h2 h4; grind⟩
  have p1 := p (n g.y) G.2.1 d0 d1; have p2 := p (n h.y) H.2.1 (show 0 ≤ 1 - d by grind) (by grind)
  unfold flatAb
  exact ⟨⟨lerp_nonneg f0 f1 (n _) (n _), lerp_most f0 f1 G.1 H.1⟩, ⟨lerp_nonneg f0 f1 (n _) (n _), lerp_most f0 f1 G.2.2 H.2.2⟩, ⟨lerp_nonneg f0 f1 p1.1 p2.1, lerp_most f0 f1 p1.2 p2.2⟩⟩

/-- a product of a number from a table and a distance -/
theorem term_off {s n x N Nm X p : Rat} (hs : Scale s) (hn : ab (n / s - N) ≤ (2 * Nm + 1 / 100) * u) (hN : ab N ≤ Nm) (N1 : Nm ≤ 1) (hx : Dist x X)
    (hp : p = n * x ∨ Rounds (n * x) p) : ab (p / s - N * X) ≤ (4 * (Nm * ab X) + 1 / 50) * u ∧ ab (N * X) ≤ Nm * ab X := by
  have s0 := hs.pos
  have es : s * (n / s) = n := by have := Rat.div_mul_cancel (a := n) (b := s) (by grind); grind
  have X0 := ab_nonneg X; have X1 := hx.1; have N0 := Rat.le_trans (ab_nonneg N) hN
  have U := u_pos
  have nx : Nm * ab X ≤ 1 := by have := mul_le N0 (show (0 : Rat) ≤ 1 by decide +kernel) N1 X1; grind
  have nx0 := Rat.mul_nonneg N0 X0
  have t1 := ab_mul_le hN hx.2; have t2 := ab_mul_le hn (Rat.le_refl (a := ab X)); have t3 := ab_mul_le hn hx.2; have t0 := ab_mul_le hN (Rat.le_refl (a := ab X))
  have k1 : Nm * speck ≤ 1 / 1000 * u := by
    have := Rat.mul_le_mul_of_nonneg_right N1 (show 0 ≤ speck by decide +kernel); have : 1 * speck ≤ 1 / 1000 * u := by decide +kernel
    grind
  have k2 : (2 * Nm + 1 / 100) * u * (u * ab X + speck) ≤ 1 / 1000 * u := by
    have b1 := Rat.mul_le_mul_of_nonneg_left X1 (Rat.le_of_lt U)
    have b2 : speck ≤ u := by decide +kernel
    have a1 := mul_le (a := (2 * Nm + 1 / 100) * u) (b := 3 * u) (c := u * ab X + speck) (d := 2 * u) (Rat.mul_nonneg (by grind) (Rat.le_of_lt U)) (by decide +kernel)
      (Rat.mul_le_mul_of_nonneg_right (by grind) (Rat.le_of_lt U)) (by grind)
    exact Rat.le_trans a1 (by decide +kernel)
  have k3 : (2 * Nm + 1 / 100) * u * ab X ≤ 2 * (Nm * ab X) * u + 1 / 100 * u := by
    have := Rat.mul_le_mul_of_nonneg_left X1 (show 0 ≤ 1 / 100 * u by decide +kernel); grind
  have s1 := ab_add (N * (x - X) + (n / s - N) * X) ((n / s - N) * (x - X)); have s2 := ab_add (N * (x - X)) ((n / s - N) * X)
  have h1 : ab (n / s * x - N * X) ≤ (3 * (Nm * ab X) + 12 / 1000) * u := by
    rw [show n / s * x - N * X = N * (x - X) + (n / s - N) * X + (n / s - N) * (x - X) by grind]; grind
  have s3 := ab_add (N * X) (n / s * x - N * X); rw [show N * X + (n / s * x - N * X) = n / s * x by grind] at s3
  have k4 : (3 * (Nm * ab X) + 12 / 1000) * u ≤ 1 / 1000 := by
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (show 3 * (Nm * ab X) + 12 / 1000 ≤ 4 by grind) (Rat.le_of_lt U)) (by decide +kernel)
  have h2 := part_scaled (x := n / s * x) hs (by rw [show s * (n / s * x) = s * (n / s) * x by grind, es]; exact hp) (by grind)
  have h3 := Rat.mul_le_mul_of_nonneg_left (show ab (n / s * x) ≤ Nm * ab X + 1 / 1000 by grind) (Rat.le_of_lt U)
  have h4 := ab_via (p / s) (n / s * x) (N * X)
  have : 2 * speck ≤ 1 / 1000 * u := by decide +kernel
  exact ⟨by grind, t0⟩

/-- a sum of two values with a scale -/
theorem sum_off {s p q P Q r m e f : Rat} (hs : Scale s) (h : Rounds (p + q) r) (hp : ab (p / s - P) ≤ e * u) (hq : ab (q / s - Q) ≤ f * u)
    (hm : ab (P + Q) ≤ m) (m1 : m ≤ 20) (e1 : e + f ≤ 1000) : ab (r / s - (P + Q)) ≤ (e + f + m + 1 / 1000) * u := by
  have s0 := hs.pos
  have hs' : ∀ x : Rat, s * (x / s) = x := fun x => by have := Rat.div_mul_cancel (a := x) (b := s) (by grind); grind
  have e' : p + q = s * (p / s + q / s) := by have := hs' p; have := hs' q; grind
  have a2 := ab_add (p / s - P) (q / s - Q)
  rw [show p / s - P + (q / s - Q) = p / s + q / s - (P + Q) by grind] at a2
  have a3 : ab (p / s + q / s - (P + Q)) ≤ (e + f) * u := by grind
  have a4 := ab_add (P + Q) (p / s + q / s - (P + Q)); rw [show P + Q + (p / s + q / s - (P + Q)) = p / s + q / s by grind] at a4
  have a5 := Rat.mul_le_mul_of_nonneg_right e1 (Rat.le_of_lt u_pos)
  have a6 : 1000 * u ≤ 1 / 10000 := by decide +kernel
  have a7 := part_scaled (x := p / s + q / s) hs (Or.inr (by rw [← e']; exact h)) (by grind)
  have a8 := Rat.mul_le_mul_of_nonneg_left (show ab (p / s + q / s) ≤ m + 1 / 10000 by grind) (Rat.le_of_lt u_pos)
  have a9 := ab_via (r / s) (p / s + q / s) (P + Q)
  have : 2 * speck ≤ 1 / 10000 * u := by decide +kernel
  have := u_pos
  grind

/-- what is known about the numbers for a lattice point -/
structure Node (s d : Rat) (g h : Vec) (n : Flat) : Prop where
  a : ab (n.a / s - (flat d g h).a) ≤ (2 * (flatAb d g h).a + 1 / 100) * u
  b : ab (n.b / s - (flat d g h).b) ≤ (2 * (flatAb d g h).b + 1 / 100) * u
  c : ab (n.c / s - (flat d g h).c) ≤ (2 * (flatAb d g h).c + 1 / 100) * u

theorem corner_le {d X Z : Rat} (d0 : 0 ≤ d) (d1 : d ≤ 1) (X0 : 0 ≤ X) (X1 : X ≤ 1) (Z0 : 0 ≤ Z) (Z1 : Z ≤ 1) : corner d X Z ≤ 2 :=
  lerp_most (fade_nonneg d0) (fade_le d1) (two_le3 X1 d1 Z1 X0 d0 Z0).2 (two_le3 X1 (show 1 - d ≤ 1 by grind) Z1 X0 (by grind) Z0).2

theorem corner_off {s d : Rat} (hs : Scale s) (d0 : 0 ≤ d) (d1 : d ≤ 1) {g h : Vec} (hg : g.Two) (hh : h.Two) {n : Flat} (hn : Node s d g h n) {x z X Z r : Rat}
    (hx : Dist x X) (hz : Dist z Z) (hr : onPlane all n x z r) : Off (r / s) ((flat d g h).at X Z) (corner d (ab X) (ab Z)) (6 * corner d (ab X) (ab Z) + 1 / 10) := by
  obtain ⟨p, h1, q, h2, w, h3, h4⟩ := hr
  have G := flatAb_ge d0 d1 g h; have L := flatAb_le d0 d1 hg hh; have C := corner_ge d0 d1 hg hh (ab_nonneg X) (ab_nonneg Z)
  have K := corner_le d0 d1 (ab_nonneg X) hx.1 (ab_nonneg Z) hz.1
  have a := term_off hs hn.a G.1 L.1.2 hx h1; have b := term_off hs hn.b G.2.1 L.2.1.2 hz h2
  have p1 := Rat.mul_nonneg L.1.1 (ab_nonneg X); have p2 := Rat.mul_nonneg L.2.1.1 (ab_nonneg Z)
  have s1 := ab_add ((flat d g h).a * X) ((flat d g h).b * Z)
  have t1 := sum_off hs h3.near a.1 b.1 (m := (flatAb d g h).a * ab X + (flatAb d g h).b * ab Z) (by grind) (by grind) (by grind)
  have s2 := ab_add ((flat d g h).a * X + (flat d g h).b * Z) (flat d g h).c
  have t2 := sum_off hs h4.near t1 hn.c (m := corner d (ab X) (ab Z)) (by grind) (by grind) (by grind)
  exact ⟨by unfold Flat.at; grind, Rat.le_trans t2 (Rat.mul_le_mul_of_nonneg_right (by grind) (Rat.le_of_lt u_pos))⟩

/-! ## The cell -/

theorem mid_half {x : Rat} (x0 : 0 ≤ x) (x1 : x ≤ 1) : mid x ≤ 1 / 2 := by
  rw [mid_eq]
  rcases Rat.le_total (a := x) (b := 1 / 2) with h | h
  · have := fade_half x0 h; have := Rat.mul_nonneg (show 0 ≤ 1 - 2 * x by grind) (show 0 ≤ 1 - 2 * fade x by grind); grind
  · have := fade_half (t := 1 - x) (by grind) (by grind); rw [fade_refl] at this
    have := Rat.mul_nonneg (show 0 ≤ 2 * x - 1 by grind) (show 0 ≤ 2 * fade x - 1 by grind); grind

/-- both ends of a step along one direction -/
theorem corner_sides {d x z : Rat} (d0 : 0 ≤ d) (d1 : d ≤ 1) (x0 : 0 ≤ x) (x1 : x ≤ 1) (z0 : 0 ≤ z) :
    corner d x z + corner d (1 - x) z ≤ 2 + 2 * z ∧ corner d z x + corner d z (1 - x) ≤ 2 + 2 * z := by
  have f0 := fade_nonneg d0; have f1 := fade_le d1; have h := mid_half d0 d1
  have a := lerp_mono f0 f1 (two_sides x0 x1 d0 z0) (two_sides x0 x1 (show 0 ≤ 1 - d by grind) z0)
  have e : lerp (fade d) (1 + 2 * d + 2 * z) (1 + 2 * (1 - d) + 2 * z) = 1 + 2 * mid d + 2 * z := by unfold mid lerp; grind
  rw [e] at a
  have b : corner d x z + corner d (1 - x) z ≤ 2 + 2 * z := by
    refine Rat.le_trans ?_ (show 1 + 2 * mid d + 2 * z ≤ 2 + 2 * z by grind)
    refine Rat.le_trans ?_ a
    unfold corner lerp; grind
  have sw : ∀ p q : Rat, corner d p q = corner d q p := by
    intro p q; unfold corner
    rw [two_swap1 p, two_swap2 d, two_swap1 d, two_swap1 p, two_swap2 (1 - d), two_swap1 (1 - d)]
  exact ⟨b, by rw [sw z x, sw z (1 - x)]; exact b⟩

theorem high_corner (x d z : Rat) : lerp (fade z) (lerp (fade x) (corner d x z) (corner d (1 - x) z)) (lerp (fade x) (corner d x (1 - z)) (corner d (1 - x) (1 - z))) = high x d z := by
  unfold corner high
  rw [lerp_swap (fade x), lerp_swap (fade x)]

theorem ours_top : (ways.all fun a => ways.all fun c => Nat.ble (a.2.1 * (2000 + 2 * c.2.2) + c.2.1 * (2000 + 2 * a.2.2)) 2535000) = true := by decide +kernel

theorem ours_sum {i k : Nat} {x z : Rat} (hx : Part i x) (hz : Part k z) :
    ((way i).2.1 : Rat) / 100 * (2 + 2 * mid z) + ((way k).2.1 : Rat) / 100 * (2 + 2 * mid x) ≤ 2535 / 100 := by
  have h := List.all_eq_true.1 ours_top _ (way_mem hx.lt)
  have h := Nat.le_of_ble_eq_true (List.all_eq_true.1 h _ (way_mem hz.lt))
  have a := hx.mid; have c := hz.mid
  generalize way i = p at *; generalize way k = r at *
  have h : ((p.2.1 * (2000 + 2 * r.2.2) + r.2.1 * (2000 + 2 * p.2.2) : Nat) : Rat) ≤ (2535000 : Nat) := by exact_mod_cast h
  push_cast at h
  have pos : ∀ n : Nat, (0 : Rat) ≤ (n : Rat) / 100 := by
    intro n
    have : (0 : Rat) ≤ n := by exact_mod_cast Nat.zero_le n
    grind
  have h1 := Rat.mul_le_mul_of_nonneg_left (show 2 + 2 * mid z ≤ 2 + 2 * ((r.2.2 : Rat) / 1000) by grind) (pos p.2.1)
  have h2 := Rat.mul_le_mul_of_nonneg_left (show 2 + 2 * mid x ≤ 2 + 2 * ((p.2.2 : Rat) / 1000) by grind) (pos r.2.1)
  have n : ((2535000 : Nat) : Rat) = 2535000 := rfl
  grind

theorem small_way {i : Nat} (hi : i < 32) : ((way i).1 : Rat) / 100 ≤ 40 ∧ ((way i).2.1 : Rat) / 100 ≤ 40 := by
  have h := List.all_eq_true.1 way_small _ (way_mem hi)
  rw [Bool.and_eq_true] at h
  have h1 : ((way i).1 : Rat) ≤ (4000 : Nat) := by exact_mod_cast Nat.le_of_ble_eq_true h.1
  have h2 : ((way i).2.1 : Rat) ≤ (4000 : Nat) := by exact_mod_cast Nat.le_of_ble_eq_true h.2
  have n : ((4000 : Nat) : Rat) = 4000 := rfl
  constructor <;> grind

def cellMost : Rat := 34

/-- **Rounding in `add_cells`**: with the amplitude `s` it is at most 34 units of 2^-24 times `s` -/
theorem cells_off {s d : Rat} (hs : Scale s) (d0 : 0 ≤ d) (d1 : d ≤ 1) {g : Corners} (hg : ∀ i j k, (g i j k).Two) {n : Nat → Nat → Flat}
    (hn : ∀ i < 2, ∀ k < 2, Node s d (g i 0 k) (g i 1 k) (n i k)) {x z r : Rat} (x0 : 0 ≤ x) (x1 : x ≤ 1) (z0 : 0 ≤ z) (z1 : z ≤ 1) (h : cellOf all n x z r) :
    ab (r / s - noise g x d z) ≤ cellMost * u := by
  obtain ⟨i, hx⟩ := partOf x0 x1; obtain ⟨k, hz⟩ := partOf z0 z1
  obtain ⟨x', h1, z', h2, a, h3, t, h4, q0, k0, q1, k1, v0, hv0, q2, k2, q3, k3, v1, hv1, h5⟩ := h
  obtain ⟨ex, ex0, ex1, hex, hex', _⟩ := hx.ours _ h3; obtain ⟨ez, ez0, ez1, hez, hez', _⟩ := hz.ours _ h4
  have ax : ab x = x := ab_of_nonneg x0; have az : ab z = z := ab_of_nonneg z0
  have ax' : ab (x - 1) = 1 - x := by rw [ab_of_nonpos (by grind)]; grind
  have az' : ab (z - 1) = 1 - z := by rw [ab_of_nonpos (by grind)]; grind
  have dx := Dist.refl x0 x1; have dz := Dist.refl z0 z1; have dx' := Dist.sub x0 x1 h1; have dz' := Dist.sub z0 z1 h2
  have o0 := corner_off hs d0 d1 (hg 0 0 0) (hg 0 1 0) (hn 0 (by omega) 0 (by omega)) dx dz k0
  have o1 := corner_off hs d0 d1 (hg 1 0 0) (hg 1 1 0) (hn 1 (by omega) 0 (by omega)) dx' dz k1
  have o2 := corner_off hs d0 d1 (hg 0 0 1) (hg 0 1 1) (hn 0 (by omega) 1 (by omega)) dx dz' k2
  have o3 := corner_off hs d0 d1 (hg 1 0 1) (hg 1 1 1) (hn 1 (by omega) 1 (by omega)) dx' dz' k3
  rw [ax, az] at o0; rw [ax', az] at o1; rw [ax, az'] at o2; rw [ax', az'] at o3
  have fx := fade_nonneg x0; have fx' := fade_le x1; have fz := fade_nonneg z0; have fz' := fade_le z1
  have Ex' := (small_way hx.lt).2; have Ez' := (small_way hz.lt).2
  have scaled : ∀ y : Rat, s * (y / s) = y := fun y => by have := Rat.div_mul_cancel (a := y) (b := s) (by have := hs.pos; grind); grind
  have c0 := corner_sides (x := x) (z := z) d0 d1 x0 x1 z0; have c1 := corner_sides (x := x) (z := 1 - z) d0 d1 x0 x1 (by grind)
  have c2 := corner_sides (x := z) (z := x) d0 d1 z0 z1 x0; have c3 := corner_sides (x := z) (z := 1 - x) d0 d1 z0 z1 (by grind)
  generalize hE : ((way i).2.1 : Rat) / 100 = E at *
  generalize hF : ((way k).2.1 : Rat) / 100 = F' at *
  have E0 : 0 ≤ E := by grind
  have E5 : ∀ {D : Rat}, 0 ≤ D → D ≤ 4 → E * D ≤ 160 := by
    intro D h2 h3
    have a := mul_le E0 (show (0 : Rat) ≤ 4 by decide +kernel) Ex' h3; grind
  have same : ∀ c : Rat, lerp (fade x) c c = c := fun c => by unfold lerp; grind
  have w0 : mixf all a (s * (q0 / s)) (s * (q1 / s)) (s * (v0 / s)) := by rw [scaled, scaled, scaled]; exact hv0
  have w1 : mixf all a (s * (q2 / s)) (s * (q3 / s)) (s * (v1 / s)) := by rw [scaled, scaled, scaled]; exact hv1
  have w2 : mixf all t (s * (v0 / s)) (s * (v1 / s)) (s * (r / s)) := by rw [scaled, scaled, scaled]; exact h5
  have L0 := (stepOff hs w0 fx fx' ex0 (by grind) hex o0 o1 c0.1 (by grind) (by grind) hex')
  have L1 := (stepOff hs w1 fx fx' ex0 (by grind) hex o2 o3 c1.1 (by grind) (by grind) hex')
  rw [same] at L0 L1
  have m0 := lerp_mono fx fx' c2.2 c3.2
  have m1 : lerp (fade x) (corner d x z) (corner d (1 - x) z) + lerp (fade x) (corner d x (1 - z)) (corner d (1 - x) (1 - z)) ≤ 2 + 2 * mid x := by
    have e1 : lerp (fade x) (2 + 2 * x) (2 + 2 * (1 - x)) = 2 + 2 * mid x := by unfold mid lerp; grind
    rw [e1] at m0; refine Rat.le_trans ?_ m0; unfold lerp; grind
  have mx := mid_half x0 x1
  have b0 := E5 (D := 2 + 2 * z) (by grind) (by grind); have b1 := E5 (D := 2 + 2 * (1 - z)) (by grind) (by grind)
  have L2 := stepOff (k := 7) (ca := 1 / 10 + E * (2 + 2 * z) + 1 / 16) (cb := 1 / 10 + E * (2 + 2 * (1 - z)) + 1 / 16) hs w2 fz fz' ez0 (by grind) hez
    (L0.more Rat.le_refl (by grind)) (L1.more Rat.le_refl (by grind)) m1 (by grind) (by grind) hez'
  rw [high_corner] at L2
  have e3 : lerp (fade z) (1 / 10 + E * (2 + 2 * z) + 1 / 16) (1 / 10 + E * (2 + 2 * (1 - z)) + 1 / 16) = 1 / 10 + 1 / 16 + E * (2 + 2 * mid z) := by unfold mid lerp; grind
  rw [e3] at L2
  have m3 := L2.off
  rw [noise_flat]
  have m4 := high_le x0 x1 d0 d1 z0 z1
  have m5 := ours_sum hx hz
  rw [hE, hF] at m5
  refine Rat.le_trans m3 (Rat.mul_le_mul_of_nonneg_right ?_ (Rat.le_of_lt u_pos))
  unfold perlinMax at m4; unfold cellMost; grind

end MeasureProof
