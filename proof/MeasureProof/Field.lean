import MeasureProof.Lines

/-! # A noise everywhere

A noise has a gradient at every lattice point (`Field`). `Field.at` is its value without rounding, at any place. It doesn't matter which lattice cell is
taken for a place on its edge (`field_cell`), it is at most `perlinMax` (`field_le`), and `field_slope` says how much it changes when the place moves. -/

namespace MeasureProof

/-- the gradients at the lattice points -/
abbrev Field := Int → Int → Int → Vec

def Field.Two (G : Field) : Prop := ∀ i j k, (G i j k).Two

/-- the corners of a lattice cell -/
def corners (G : Field) (i j k : Int) : Corners := fun a b c => G (i + a) (j + b) (k + c)

def Field.at (G : Field) (X Y Z : Rat) : Rat := noise (corners G X.floor Y.floor Z.floor) (X - X.floor) (Y - Y.floor) (Z - Z.floor)

/-! ## As a plane -/

/-- the numbers of the lattice points from `gx` and `gz` on, for a plane at height `d` over the lattice points `j` -/
def planeOf (G : Field) (j : Int) (d : Rat) (gx gz : Int) (i k : Nat) : Flat := flat d (G (gx + i) j (gz + k)) (G (gx + i) (j + 1) (gz + k))

theorem plane_cell {n m i k : Nat} (f : Nat → Nat → Flat) {x z : Rat} (hi : i + 1 < n) (hk : k + 1 < m) (x0 : (i : Rat) ≤ x) (x1 : x ≤ i + 1) (z0 : (k : Rat) ≤ z) (z1 : z ≤ k + 1) :
    plane n m (fun i k => (f i k).a) (fun i k => (f i k).b) (fun i k => (f i k).c) x z = onFlat (fun p q => f (i + p) (k + q)) (x - i) (z - k) := by
  have a := line_near x0 x1; have b := line_near z0 z1
  have e1 : x - ((i + 1 : Nat) : Rat) = x - i - 1 := by push_cast; grind
  have e2 : z - ((k + 1 : Nat) : Rat) = z - k - 1 := by push_cast; grind
  unfold plane
  rw [sum_two hi fun j hj h1 h2 => by
    have h := line_far x0 x1 h1 h2
    rw [h.1, h.2.2.2.1, sum_congr (g := fun _ => 0) (n := m) fun l _ => by grind, sum_zero]]
  rw [sum_two hk fun j hj h1 h2 => by have h := line_far z0 z1 h1 h2; rw [h.1, h.2.2.2.1]; grind,
    sum_two hk fun j hj h1 h2 => by have h := line_far z0 z1 h1 h2; rw [h.1, h.2.2.2.1]; grind]
  unfold xt
  rw [a.1, a.2.2.2.1, b.1, b.2.2.2.1, e1, e2]
  unfold onFlat Flat.at
  simp only [Nat.add_zero]
  generalize f i k = p; generalize f (i + 1) k = q; generalize f i (k + 1) = r; generalize f (i + 1) (k + 1) = s
  generalize fade (x - i) = X; generalize fade (z - k) = Z
  unfold lerp; grind

theorem fair_plane {G : Field} (hG : G.Two) (j : Int) {d : Rat} (d0 : 0 ≤ d) (d1 : d ≤ 1) (gx gz : Int) :
    Fair (fun i k => (planeOf G j d gx gz i k).a) (fun i k => (planeOf G j d gx gz i k).b) (fun i k => (planeOf G j d gx gz i k).c) := by
  have key := fun i k => And.intro (flatAb_ge d0 d1 (G (gx + (i : Nat)) j (gz + (k : Nat))) (G (gx + i) (j + 1) (gz + k))) (flatAb_le d0 d1 (hG (gx + i) j (gz + k)) (hG (gx + i) (j + 1) (gz + k)))
  refine ⟨fun i k => ?_, fun i k => ?_, fun i k => ?_⟩
  · have := key i k; unfold planeOf; grind
  · have := key i k; unfold planeOf; grind
  · have h := (key i k).1.2.2
    refine Rat.le_trans h ?_
    have g1 := (hG (gx + i) j (gz + k)).le.2.1; have g2 := (hG (gx + i) (j + 1) (gz + k)).le.2.1
    have a1 := Rat.mul_le_mul_of_nonneg_right g1 d0; have a2 := Rat.mul_le_mul_of_nonneg_right g2 (show 0 ≤ 1 - d by grind)
    have a := lerp_mono (fade_nonneg d0) (fade_le d1) a1 a2
    have b := mid_half d0 d1
    have e : lerp (fade d) (1 * d) (1 * (1 - d)) = mid d := by unfold mid lerp; grind
    rw [e] at a
    unfold flatAb; exact Rat.le_trans a b

/-- the value in a lattice cell is the one of the plane, for every plane that has the cell -/
theorem noise_plane (G : Field) (j : Int) (d : Rat) {gx gz : Int} {n m i k : Nat} (hi : i + 1 < n) (hk : k + 1 < m) {X Z : Rat}
    (x0 : ((gx + i : Int) : Rat) ≤ X) (x1 : X ≤ ((gx + i : Int) : Rat) + 1) (z0 : ((gz + k : Int) : Rat) ≤ Z) (z1 : Z ≤ ((gz + k : Int) : Rat) + 1) :
    noise (corners G (gx + i) j (gz + k)) (X - (gx + i : Int)) d (Z - (gz + k : Int)) =
    plane n m (fun i k => (planeOf G j d gx gz i k).a) (fun i k => (planeOf G j d gx gz i k).b) (fun i k => (planeOf G j d gx gz i k).c) (X - gx) (Z - gz) := by
  push_cast at *
  rw [plane_cell (planeOf G j d gx gz) hi hk (by grind) (by grind) (by grind) (by grind), noise_flat, show X - gx - i = X - (gx + i) by grind, show Z - gz - k = Z - (gz + k) by grind]
  congr 1
  funext p q
  unfold flats corners planeOf
  have z : ∀ a : Int, a + ((0 : Nat) : Int) = a := fun a => by omega
  have o : ∀ a : Int, a + ((1 : Nat) : Int) = a + 1 := fun a => by omega
  rw [z, o, Int.natCast_add, Int.natCast_add, Int.add_assoc, Int.add_assoc]

theorem floor_spec (X : Rat) : (X.floor : Rat) ≤ X ∧ X ≤ X.floor + 1 := ⟨Rat.floor_le X, by have := Rat.lt_floor (x := X); grind⟩

/-- **For a place on the edge of a lattice cell every cell next to it gives the same** -/
theorem field_cell (G : Field) {i k : Int} {X Y Z : Rat} (x0 : (i : Rat) ≤ X) (x1 : X ≤ i + 1) (z0 : (k : Rat) ≤ Z) (z1 : Z ≤ k + 1) :
    noise (corners G i Y.floor k) (X - i) (Y - Y.floor) (Z - k) = G.at X Y Z := by
  have fl : ∀ {i : Int} {X : Rat}, (i : Rat) ≤ X → X ≤ i + 1 → ∃ p : Nat, p < 2 ∧ X.floor = i + p := by
    intro i X h0 h1
    have a : i ≤ X.floor := Rat.le_floor_iff.2 h0
    have b : X.floor ≤ i + 1 := by
      have : (X.floor : Rat) ≤ ((i + 1 : Int) : Rat) := by push_cast; exact Rat.le_trans (Rat.floor_le X) h1
      exact_mod_cast this
    exact ⟨(X.floor - i).toNat, by omega, by omega⟩
  obtain ⟨p, p1, hp⟩ := fl x0 x1; obtain ⟨q, q1, hq⟩ := fl z0 z1
  have fx := floor_spec X; have fz := floor_spec Z
  have a := noise_plane G Y.floor (Y - Y.floor) (gx := i) (gz := k) (n := 3) (m := 3) (i := 0) (k := 0) (by omega) (by omega) (X := X) (Z := Z)
    (by push_cast; grind) (by push_cast; grind) (by push_cast; grind) (by push_cast; grind)
  have b := noise_plane G Y.floor (Y - Y.floor) (gx := i) (gz := k) (n := 3) (m := 3) (i := p) (k := q) (by omega) (by omega) (X := X) (Z := Z)
    (by rw [← hp]; exact fx.1) (by rw [← hp]; exact fx.2) (by rw [← hq]; exact fz.1) (by rw [← hq]; exact fz.2)
  rw [← hp, ← hq] at b
  have z : ∀ a : Int, a + ((0 : Nat) : Int) = a := fun a => by omega
  rw [z, z] at a
  unfold Field.at; rw [b, a]

theorem frac_le (Y : Rat) : 0 ≤ Y - Y.floor ∧ Y - Y.floor ≤ 1 := by have := floor_spec Y; constructor <;> grind

theorem corners_two {G : Field} (hG : G.Two) (i j k : Int) : ∀ a b c, (corners G i j k a b c).Two := fun _ _ _ => hG _ _ _

/-- **A noise is nowhere over `PERLIN_MAX`** -/
theorem field_le {G : Field} (hG : G.Two) (X Y Z : Rat) : ab (G.at X Y Z) ≤ perlinMax := by
  have x := frac_le X; have y := frac_le Y; have z := frac_le Z
  exact noise_le (corners_two hG _ _ _) x.1 x.2 y.1 y.2 z.1 z.2

/-- **How much a noise changes** when the place moves by at most `r` in both directions -/
theorem field_slope {G : Field} (hG : G.Two) {X X' Y Z Z' r : Rat} (hx : ab (X' - X) ≤ r) (hz : ab (Z' - Z) ≤ r) : ab (G.at X' Y Z' - G.at X Y Z) ≤ 13 / 2 * r := by
  -- a part of the lattice that has both
  have win : ∀ X X' : Rat, ∃ (g : Int) (n p q : Nat), p + 1 < n ∧ q + 1 < n ∧ X.floor = g + p ∧ X'.floor = g + q := by
    intro X X'
    rcases Int.le_total X.floor X'.floor with h | h
    · exact ⟨X.floor, (X'.floor - X.floor).toNat + 2, 0, (X'.floor - X.floor).toNat, by omega, by omega, by omega, by omega⟩
    · exact ⟨X'.floor, (X.floor - X'.floor).toNat + 2, (X.floor - X'.floor).toNat, 0, by omega, by omega, by omega, by omega⟩
  obtain ⟨gx, n, p, q, p1, q1, hp, hq⟩ := win X X'; obtain ⟨gz, m, p', q', p1', q1', hp', hq'⟩ := win Z Z'
  have y := frac_le Y
  have fx := floor_spec X; have fx' := floor_spec X'; have fz := floor_spec Z; have fz' := floor_spec Z'
  unfold Field.at
  rw [hp] at fx ⊢; rw [hq] at fx' ⊢; rw [hp'] at fz ⊢; rw [hq'] at fz' ⊢
  rw [noise_plane G Y.floor (Y - Y.floor) q1 q1' fx'.1 fx'.2 fz'.1 fz'.2, noise_plane G Y.floor (Y - Y.floor) p1 p1' fx.1 fx.2 fz.1 fz.2]
  have b : ∀ {g : Int} {n p : Nat} {X : Rat}, p + 1 < n → ((g + p : Int) : Rat) ≤ X ∧ X ≤ ((g + p : Int) : Rat) + 1 → 0 ≤ X - g ∧ X - g ≤ (n : Rat) - 1 := by
    intro g n p X h1 h2
    have e : ((p + 2 : Nat) : Rat) ≤ n := by exact_mod_cast (by omega : p + 2 ≤ n)
    have e2 : (0 : Rat) ≤ p := by exact_mod_cast Nat.zero_le _
    push_cast at h2 e; constructor <;> grind
  have b1 := b p1 fx; have b2 := b q1 fx'; have b3 := b p1' fz; have b4 := b q1' fz'
  exact plane_slope (fair_plane hG _ y.1 y.2 gx gz) (by omega) (by omega) b1.1 b1.2 b3.1 b3.2 b2.1 b2.2 b4.1 b4.2 (by rw [show X' - gx - (X - gx) = X' - X by grind]; exact hx)
    (by rw [show Z' - gz - (Z - gz) = Z' - Z by grind]; exact hz)

/-! ## The height -/

theorem fade_change {a b : Rat} (a0 : 0 ≤ a) (a1 : a ≤ 1) (b0 : 0 ≤ b) (b1 : b ≤ 1) : ab (fade b - fade a) ≤ 15 / 8 * ab (b - a) := by
  have top : ∀ u : Rat, 0 ≤ u → u ≤ 1 → ab (fade1 u) ≤ 15 / 8 := by
    intro v v0 v1
    have p : 0 ≤ v * (1 - v) := Rat.mul_nonneg v0 (by grind)
    have q : v * (1 - v) ≤ 1 / 4 := by have := sq_nonneg (v - 1 / 2); grind
    have := mul_le p (show (0 : Rat) ≤ 1 / 4 by decide +kernel) q q
    have e : fade1 v = 30 * (v * (1 - v) * (v * (1 - v))) := by unfold fade1; grind
    have := Rat.mul_nonneg p p
    rw [e, ab_of_nonneg (by grind)]; grind
  rcases Rat.le_total (a := a) (b := b) with h | h
  · have := Slope.change (fade_slope a b h) (fun u h0 h1 => top u (by grind) (by grind)) h
    rw [ab_of_nonneg (show 0 ≤ b - a by grind)]; exact this
  · have := Slope.change (fade_slope b a h) (fun u h0 h1 => top u (by grind) (by grind)) h
    rw [ab_sub_comm, ab_sub_comm b a, ab_of_nonneg (show 0 ≤ a - b by grind)]; exact this

/-- when only the height in the lattice cell changes -/
theorem noise_height {g : Corners} (hg : ∀ i j k, (g i j k).Two) {x y y' z : Rat} (x0 : 0 ≤ x) (x1 : x ≤ 1) (y0 : 0 ≤ y) (y1 : y ≤ 1) (y0' : 0 ≤ y') (y1' : y' ≤ 1) (z0 : 0 ≤ z) (z1 : z ≤ 1) :
    ab (noise g x y' z - noise g x y z) ≤ 17 / 2 * ab (y' - y) := by
  have fx := fade_nonneg x0; have fx' := fade_le x1; have fz := fade_nonneg z0; have fz' := fade_le z1; have fy := fade_nonneg y0'; have fy' := fade_le y1'
  have F := fade_change y0 y1 y0' y1'
  have D := ab_nonneg (y' - y)
  -- one corner
  have key : ∀ {g h : Vec}, g.Two → h.Two → ∀ X Z : Rat, ab X ≤ 1 → ab Z ≤ 1 →
      ab (lerp (fade y') (g.dot X y' Z) (h.dot X (y' - 1) Z) - lerp (fade y) (g.dot X y Z) (h.dot X (y - 1) Z)) ≤ 17 / 2 * ab (y' - y) := by
    intro g h hg hh X Z hX hZ
    have e : lerp (fade y') (g.dot X y' Z) (h.dot X (y' - 1) Z) - lerp (fade y) (g.dot X y Z) (h.dot X (y - 1) Z) =
        (fade y' - fade y) * (h.dot X (y - 1) Z - g.dot X y Z) + lerp (fade y') (g.y * (y' - y)) (h.y * (y' - y)) := by unfold lerp Vec.dot; grind
    have ay : ab y ≤ 1 := by rw [ab_of_nonneg y0]; exact y1
    have ay' : ab (y - 1) ≤ 1 := by rw [ab_le]; constructor <;> grind
    have a1 := Rat.le_trans (hg.dot_le X y Z) (two_le3 hX ay hZ (ab_nonneg _) (ab_nonneg _) (ab_nonneg _)).2
    have a2 := Rat.le_trans (hh.dot_le X (y - 1) Z) (two_le3 hX ay' hZ (ab_nonneg _) (ab_nonneg _) (ab_nonneg _)).2
    have a3 := ab_sub (h.dot X (y - 1) Z) (g.dot X y Z)
    have a4 := ab_mul_le F (show ab (h.dot X (y - 1) Z - g.dot X y Z) ≤ 4 by grind)
    have b1 := Rat.mul_le_mul_of_nonneg_right hg.le.2.1 D; have b2 := Rat.mul_le_mul_of_nonneg_right hh.le.2.1 D
    have a5 := ab_lerp fy fy' (show ab (g.y * (y' - y)) ≤ ab (y' - y) by rw [ab_mul]; grind) (show ab (h.y * (y' - y)) ≤ ab (y' - y) by rw [ab_mul]; grind)
    rw [show lerp (fade y') (ab (y' - y)) (ab (y' - y)) = ab (y' - y) by unfold lerp; grind] at a5
    rw [e]; have := ab_add ((fade y' - fade y) * (h.dot X (y - 1) Z - g.dot X y Z)) (lerp (fade y') (g.y * (y' - y)) (h.y * (y' - y))); grind
  have ex : ab x ≤ 1 := by rw [ab_of_nonneg x0]; exact x1
  have ez : ab z ≤ 1 := by rw [ab_of_nonneg z0]; exact z1
  have ex' : ab (x - 1) ≤ 1 := by rw [ab_le]; constructor <;> grind
  have ez' : ab (z - 1) ≤ 1 := by rw [ab_le]; constructor <;> grind
  have k0 := key (hg 0 0 0) (hg 0 1 0) x z ex ez; have k1 := key (hg 1 0 0) (hg 1 1 0) (x - 1) z ex' ez
  have k2 := key (hg 0 0 1) (hg 0 1 1) x (z - 1) ex ez'; have k3 := key (hg 1 0 1) (hg 1 1 1) (x - 1) (z - 1) ex' ez'
  have m := ab_mix_le fz fz' (ab_mix_le fx fx' k0 k1) (ab_mix_le fx fx' k2 k3)
  have e : noise g x y' z - noise g x y z =
      lerp (fade z) (lerp (fade x) (lerp (fade y') ((g 0 0 0).dot x y' z) ((g 0 1 0).dot x (y' - 1) z) - lerp (fade y) ((g 0 0 0).dot x y z) ((g 0 1 0).dot x (y - 1) z))
        (lerp (fade y') ((g 1 0 0).dot (x - 1) y' z) ((g 1 1 0).dot (x - 1) (y' - 1) z) - lerp (fade y) ((g 1 0 0).dot (x - 1) y z) ((g 1 1 0).dot (x - 1) (y - 1) z)))
        (lerp (fade x) (lerp (fade y') ((g 0 0 1).dot x y' (z - 1)) ((g 0 1 1).dot x (y' - 1) (z - 1)) - lerp (fade y) ((g 0 0 1).dot x y (z - 1)) ((g 0 1 1).dot x (y - 1) (z - 1)))
        (lerp (fade y') ((g 1 0 1).dot (x - 1) y' (z - 1)) ((g 1 1 1).dot (x - 1) (y' - 1) (z - 1)) - lerp (fade y) ((g 1 0 1).dot (x - 1) y (z - 1)) ((g 1 1 1).dot (x - 1) (y - 1) (z - 1)))) := by
    unfold noise; dsimp only
    generalize (g 0 0 0).dot x y' z = a0; generalize (g 0 1 0).dot x (y' - 1) z = a1; generalize (g 1 0 0).dot (x - 1) y' z = a2; generalize (g 1 1 0).dot (x - 1) (y' - 1) z = a3
    generalize (g 0 0 1).dot x y' (z - 1) = a4; generalize (g 0 1 1).dot x (y' - 1) (z - 1) = a5; generalize (g 1 0 1).dot (x - 1) y' (z - 1) = a6; generalize (g 1 1 1).dot (x - 1) (y' - 1) (z - 1) = a7
    generalize (g 0 0 0).dot x y z = b0; generalize (g 0 1 0).dot x (y - 1) z = b1; generalize (g 1 0 0).dot (x - 1) y z = b2; generalize (g 1 1 0).dot (x - 1) (y - 1) z = b3
    generalize (g 0 0 1).dot x y (z - 1) = b4; generalize (g 0 1 1).dot x (y - 1) (z - 1) = b5; generalize (g 1 0 1).dot (x - 1) y (z - 1) = b6; generalize (g 1 1 1).dot (x - 1) (y - 1) (z - 1) = b7
    generalize fade x = X; generalize fade y = Y; generalize fade y' = Y'; generalize fade z = Z
    unfold lerp; grind
  have l : ∀ t a b : Rat, lerp t a b = (1 - t) * a + t * b := by intro t a b; unfold lerp; grind
  rw [e, l (fade z), l (fade x), l (fade x)]; exact m

end MeasureProof
