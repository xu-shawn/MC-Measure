import MeasureProof.Field
import MeasureProof.Processor

/-! # The climate in cubiomes

`gameValue` follows `sampleClimateOne264`, `sampleDoublePerlinf` and `samplePerlinf` in lib/biomenoise.c. `perlin_game` says how far a noise can be from
the exact one, `Field.at`, if the place is only known up to `r` lattice cells. -/

namespace MeasureProof

/-- `PerlinNoise` in lib/noise.h: the random bytes and where its lattice is -/
structure Perlin where
  d : Nat → Nat
  a : Rat
  b : Rat
  c : Rat

structure Perlin.Ok (p : Perlin) : Prop where
  /-- the table has 257 entries, for `p[hx+1]` -/
  last : p.d 256 = p.d 0
  a : 0 ≤ p.a ∧ p.a ≤ 256
  b : 0 ≤ p.b ∧ p.b ≤ 256
  c : 0 ≤ p.c ∧ p.c ≤ 256

/-- a whole number as a `uint8_t` -/
def last8 (i : Int) : Nat := (i % 256).toNat

/-- the gradient of a lattice point -/
def Perlin.field (p : Perlin) : Field := fun i j k => grad (p.d (last8 (p.d (last8 (p.d (last8 i) + j)) + k)))

theorem Perlin.field_two (p : Perlin) : p.field.Two := fun _ _ _ => grad_two _

/-- `v[k]` with `aa`, `ab`, `ba`, `bb` in `samplePerlinf`: the gradients at the corners of the cell with the first corner `ix iy iz` -/
def Perlin.corners (p : Perlin) (ix iy iz : Int) : Corners := fun i j k =>
  grad (p.d (last8 ((p.d (last8 ((p.d (last8 ix + i) : Int) + last8 iy) + j) : Int) + last8 iz) + k))

section
variable {m : Type → Type} [Monad m] (A : Arith m)

/-- `wrapPrecision` -/
def wrap (x : Rat) : Rat :=
  if -167772159999999960 / 10000000000 ≤ x ∧ x < 167772159999999960 / 10000000000 then x else x - (x / 33554432 + 1 / 2).floor * 33554432

/-- `(float)(x - ix)`, with `ix = floor(x)` -/
def fromCell (x : Rat) : m Rat := do A.float (← A.frac2 x x.floor)

/-- `samplePerlinf` -/
def samplePerlinf (p : Perlin) (x y z : Rat) : m Rat := do
  let x ← A.add2 (wrap x) p.a
  let y ← A.add2 (wrap y) p.b
  let z ← A.add2 (wrap z) p.c
  cellNoise A (p.corners x.floor y.floor z.floor) (← fromCell A x) (← fromCell A y) (← fromCell A z)

/-- an octave of `sampleDoublePerlinf`: `lacunarity` and `amp[i]`, and the noises of the two halves -/
structure Pair2 where
  f : Rat
  amp : Rat
  p : Perlin
  q : Perlin

/-- `1.0181268882175227`, as a double -/
def ratio : Rat := toDouble (10181268882175227 / 10000000000000000)

/-- a loop: `n` steps that start with `s` -/
def loop {α : Type} : Nat → α → (Nat → α → m α) → m α
  | 0, s, _ => pure s
  | n + 1, s, f => do f n (← loop n s f)

/-- `sampleDoublePerlinf`, with `n` octaves -/
def doublePerlinf (o : Nat → Pair2) (n : Nat) (x y z : Rat) : m Rat := loop n 0 fun i v => do
  let g ← A.mul2 (o i).f ratio
  let v ← A.add v (← A.mul (o i).amp (← samplePerlinf A (o i).p (← A.mul2 x (o i).f) (← A.mul2 y (o i).f) (← A.mul2 z (o i).f)))
  A.add v (← A.mul (o i).amp (← samplePerlinf A (o i).q (← A.mul2 x g) (← A.mul2 y g) (← A.mul2 z g)))

/-- `px` and `pz` in `sampleClimateOne264` without `SAMPLE_NO_SHIFT`, for the cell `x z`. `shift` are the octaves of the shift noise -/
def gamePlace (shift : Nat → Pair2) (n : Nat) (x z : Int) : m (Rat × Rat) := do
  let px ← A.add2 x (← A.mul (← doublePerlinf A shift n x 0 z) 4)
  let pz ← A.add2 z (← A.mul (← doublePerlinf A shift n z x 0) 4)
  return (px, pz)

/-- the climate value with the octaves `o` at that place -/
def gameValue (o : Nat → Pair2) (n : Nat) (p : Rat × Rat) : m Rat := do A.mul (← doublePerlinf A o n p.1 0 p.2) 10000
end

theorem loop_spec {α : Type} {P : Nat → α → Prop} {f : Nat → α → Can α} {s : α} (h0 : P 0 s) : ∀ {n : Nat}, (∀ i < n, ∀ s r, P i s → f i s r → P (i + 1) r) →
    ∀ {r : α}, loop n s f r → P n r
  | 0, _, _, h => by cases h; exact h0
  | n + 1, hs, r, ⟨_, h1, h2⟩ => hs n (by omega) _ _ (loop_spec h0 (fun i hi => hs i (by omega)) h1) h2

/-! ## The gradients are the right ones -/

theorem last8_lt (i : Int) : last8 i < 256 := by unfold last8; omega

theorem last8_next {p : Perlin} (hp : p.Ok) (n m : Int) {i : Nat} (hi : i < 2) (h : n = m) : p.d (last8 n + i) = p.d (last8 (m + i)) := by
  subst h
  rcases (by unfold last8; omega : last8 n + i = last8 (n + i) ∨ (last8 n + i = 256 ∧ last8 (n + i) = 0)) with h | h
  · rw [h]
  · rw [h.1, h.2, hp.last]

theorem last8_mod (a : Nat) (i : Int) : last8 ((a : Int) + last8 i) = last8 (a + i) := by unfold last8; omega

theorem corners_field {p : Perlin} (hp : p.Ok) (ix iy iz : Int) {i j k : Nat} (hi : i < 2) (hj : j < 2) (hk : k < 2) :
    p.corners ix iy iz i j k = corners p.field ix iy iz i j k := by
  unfold Perlin.corners corners Perlin.field
  rw [last8_next hp _ _ hk rfl, last8_next hp _ _ hj rfl, last8_next hp _ _ hi rfl]
  have e : ∀ (a b : Nat) (n : Int), last8 ((a : Int) + last8 n + b) = last8 (a + (n + b)) := by intro a b n; unfold last8; omega
  rw [e, e]

theorem noise_congr {g h : Corners} (H : ∀ i < 2, ∀ j < 2, ∀ k < 2, g i j k = h i j k) (x y z : Rat) : noise g x y z = noise h x y z := by
  unfold noise; dsimp only
  rw [H 0 (by omega) 0 (by omega) 0 (by omega), H 1 (by omega) 0 (by omega) 0 (by omega), H 0 (by omega) 1 (by omega) 0 (by omega), H 1 (by omega) 1 (by omega) 0 (by omega),
    H 0 (by omega) 0 (by omega) 1 (by omega), H 1 (by omega) 0 (by omega) 1 (by omega), H 0 (by omega) 1 (by omega) 1 (by omega), H 1 (by omega) 1 (by omega) 1 (by omega)]

/-! ## Other axes

The shift in z is made with `x` as the second and `z` as the first number, and tile.c goes along the lines of the shift noise. So a field is turned around,
in a way that its height is always in the middle. -/

/-- the parts of a gradient in the order of the axes `k`, `j`, `i` or `j`, `k`, `i` -/
def Vec.kji (g : Vec) : Vec := ⟨g.z, g.y, g.x⟩
def Vec.jki (g : Vec) : Vec := ⟨g.y, g.z, g.x⟩
def Field.kji (G : Field) : Field := fun k j i => (G i j k).kji
def Field.jki (G : Field) : Field := fun j k i => (G i j k).jki

theorem Vec.Two.kji {g : Vec} (h : g.Two) : g.kji.Two := by unfold Vec.Two Vec.kji at *; dsimp only; grind
theorem Vec.Two.jki {g : Vec} (h : g.Two) : g.jki.Two := by unfold Vec.Two Vec.jki at *; dsimp only; grind
theorem Field.Two.kji {G : Field} (h : G.Two) : G.kji.Two := fun _ _ _ => (h _ _ _).kji
theorem Field.Two.jki {G : Field} (h : G.Two) : G.jki.Two := fun _ _ _ => (h _ _ _).jki

theorem kji_dot (g : Vec) (x y z : Rat) : g.kji.dot z y x = g.dot x y z := by unfold Vec.kji Vec.dot; grind
theorem jki_dot (g : Vec) (x y z : Rat) : g.jki.dot y z x = g.dot x y z := by unfold Vec.jki Vec.dot; grind

theorem noise_kji (G : Field) (i j k : Int) (x y z : Rat) : noise (corners G.kji k j i) z y x = noise (corners G i j k) x y z := by
  unfold noise corners Field.kji
  dsimp only
  simp only [kji_dot]
  generalize (G (i + (0 : Nat)) (j + (0 : Nat)) (k + (0 : Nat))).dot x y z = a0; generalize (G (i + (1 : Nat)) (j + (0 : Nat)) (k + (0 : Nat))).dot (x - 1) y z = a1
  generalize (G (i + (0 : Nat)) (j + (1 : Nat)) (k + (0 : Nat))).dot x (y - 1) z = a2; generalize (G (i + (1 : Nat)) (j + (1 : Nat)) (k + (0 : Nat))).dot (x - 1) (y - 1) z = a3
  generalize (G (i + (0 : Nat)) (j + (0 : Nat)) (k + (1 : Nat))).dot x y (z - 1) = a4; generalize (G (i + (1 : Nat)) (j + (0 : Nat)) (k + (1 : Nat))).dot (x - 1) y (z - 1) = a5
  generalize (G (i + (0 : Nat)) (j + (1 : Nat)) (k + (1 : Nat))).dot x (y - 1) (z - 1) = a6; generalize (G (i + (1 : Nat)) (j + (1 : Nat)) (k + (1 : Nat))).dot (x - 1) (y - 1) (z - 1) = a7
  generalize fade x = X; generalize fade y = Y; generalize fade z = Z
  unfold lerp; grind

theorem noise_jki (G : Field) (i j k : Int) (x y z : Rat) : noise (corners G.jki j k i) y z x = noise (corners G i j k) x y z := by
  unfold noise corners Field.jki
  dsimp only
  simp only [jki_dot]
  generalize (G (i + (0 : Nat)) (j + (0 : Nat)) (k + (0 : Nat))).dot x y z = a0; generalize (G (i + (1 : Nat)) (j + (0 : Nat)) (k + (0 : Nat))).dot (x - 1) y z = a1
  generalize (G (i + (0 : Nat)) (j + (1 : Nat)) (k + (0 : Nat))).dot x (y - 1) z = a2; generalize (G (i + (1 : Nat)) (j + (1 : Nat)) (k + (0 : Nat))).dot (x - 1) (y - 1) z = a3
  generalize (G (i + (0 : Nat)) (j + (0 : Nat)) (k + (1 : Nat))).dot x y (z - 1) = a4; generalize (G (i + (1 : Nat)) (j + (0 : Nat)) (k + (1 : Nat))).dot (x - 1) y (z - 1) = a5
  generalize (G (i + (0 : Nat)) (j + (1 : Nat)) (k + (1 : Nat))).dot x (y - 1) (z - 1) = a6; generalize (G (i + (1 : Nat)) (j + (1 : Nat)) (k + (1 : Nat))).dot (x - 1) (y - 1) (z - 1) = a7
  generalize fade x = X; generalize fade y = Y; generalize fade z = Z
  unfold lerp; grind

/-! ## One noise -/

/-- **From the rounded distances to the place itself**, when that is `r` away at most and the height `h` -/
theorem place_off {G : Field} (hG : G.Two) {i k : Int} {X Y Z dx dy dz r h : Rat} (x0 : 0 ≤ dx) (x1 : dx ≤ 1) (y0 : 0 ≤ dy) (y1 : dy ≤ 1) (z0 : 0 ≤ dz) (z1 : dz ≤ 1)
    (hx : ab (i + dx - X) ≤ r) (hz : ab (k + dz - Z) ≤ r) (hy : ab (dy - (Y - Y.floor)) ≤ h) :
    ab (noise (corners G i Y.floor k) dx dy dz - G.at X Y Z) ≤ 13 / 2 * r + 17 / 2 * h := by
  have y := frac_le Y
  have a := noise_height (corners_two hG i Y.floor k) (x := dx) (z := dz) x0 x1 y.1 y.2 y0 y1 z0 z1
  have b := field_cell G (i := i) (k := k) (X := i + dx) (Y := Y) (Z := k + dz) (by grind) (by grind) (by grind) (by grind)
  rw [show (i : Rat) + dx - i = dx by grind, show (k : Rat) + dz - k = dz by grind] at b
  have c := field_slope hG (Y := Y) hx hz
  rw [← b] at c
  have d := ab_via (noise (corners G i Y.floor k) dx dy dz) (noise (corners G i Y.floor k) dx (Y - Y.floor) dz) (G.at X Y Z)
  grind

/-- a distance as a float: half a unit, and what the double before was off -/
def halfUnit : Rat := u / 2 + 1 / 1000 * u

theorem fromCell_off {x r : Rat} (h : fromCell all x r) : 0 ≤ r ∧ r ≤ 1 ∧ ab (x.floor + r - x) ≤ halfUnit := by
  obtain ⟨s, ⟨h1, h2⟩, h3, h4⟩ := h
  have f := frac_le x
  have s0 := h2.1 f.1; have s1 := h2.2 f.2
  have a : ab (x - x.floor) ≤ 1 := by rw [ab_of_nonneg f.1]; exact f.2
  have b := near2 h1 a
  have c := h3 20 (by omega) (by rw [ab_of_nonneg s0]; refine Rat.le_trans s1 (by decide +kernel))
  refine ⟨h4.1 s0, h4.2 s1, ?_⟩
  have d := ab_via r s (x - x.floor)
  rw [show (x.floor : Rat) + r - x = r - (x - x.floor) by grind]
  have : ((2 ^ 20 : Nat) : Rat) / 1048576 / 33554432 + (1 + 1) * u2 ≤ halfUnit := by decide +kernel
  grind

theorem wrap_id {x : Rat} (h : ab x ≤ 16777215) : wrap x = x := by
  have k : (16777215 : Rat) < 167772159999999960 / 10000000000 := by decide +kernel
  unfold wrap; rw [ab_le] at h
  exact ite_eq_left ⟨Rat.le_trans (by decide +kernel) h.1, by grind⟩

/-- the error of a sum of doubles where one is a number up to `b` -/
theorem place2 {x a X r e b : Rat} (h : Rounds2 (x + a) r) (hx : ab (x - X) ≤ e) (hX : ab (x + a) ≤ b) : ab (r - (X + a)) ≤ e + (b + 1) * u2 := by
  have := near2 h hX
  have := ab_via r (x + a) (X + a); rw [show x + a - (X + a) = x - X by grind] at this; grind

/-- **A noise in cubiomes**: at most 117 units off, when the numbers `x`, `y`, `z` that it gets are right up to `r` in two directions, and exact in the third,
which is the one in the middle -/
theorem perlin_game {p : Perlin} (hp : p.Ok) {x y z X Z r v b : Rat} (h : samplePerlinf all p x y z v) (bx : ab x ≤ b) (bz : ab z ≤ b) (hb : b ≤ 16777215) (hy : y = 0)
    (hx : ab (x - X) ≤ r) (hz : ab (z - Z) ≤ r) :
    ab (v - p.field.at (X + p.a) p.b (Z + p.c)) ≤ 117 * u + 13 / 2 * (r + (b + 257) * u2 + halfUnit) + 17 / 2 * halfUnit := by
  subst hy
  obtain ⟨x', h1, y', h2, z', h3, dx, h4, dy, h5, dz, h6, h7⟩ := h
  rw [wrap_id (by grind)] at h1 h3; rw [wrap_id (by decide +kernel)] at h2
  have ey : y' = p.b := h2.2 rfl
  subst ey
  have a0 : ab p.a ≤ 256 := by rw [ab_of_nonneg hp.a.1]; exact hp.a.2
  have c0 : ab p.c ≤ 256 := by rw [ab_of_nonneg hp.c.1]; exact hp.c.2
  have ex := place2 h1.1 hx (b := b + 256) (by have := ab_add x p.a; grind)
  have ez := place2 h3.1 hz (b := b + 256) (by have := ab_add z p.c; grind)
  have d1 := fromCell_off h4; have d2 := fromCell_off h5; have d3 := fromCell_off h6
  have n := game_off (g := p.corners x'.floor p.b.floor z'.floor) (fun _ _ _ => grad_two _) d1.1 d1.2.1 d2.1 d2.2.1 d3.1 d3.2.1 h7
  rw [noise_congr (g := p.corners x'.floor p.b.floor z'.floor) (h := corners p.field x'.floor p.b.floor z'.floor) (fun i hi j hj k hk => corners_field hp _ _ _ hi hj hk)] at n
  have hf := p.field_two
  have q := place_off hf (i := x'.floor) (k := z'.floor) (X := X + p.a) (Y := p.b) (Z := Z + p.c) (r := r + (b + 257) * u2 + halfUnit) (h := halfUnit)
    d1.1 d1.2.1 d2.1 d2.2.1 d3.1 d3.2.1 (by have := ab_via (x'.floor + dx) x' (X + p.a); grind) (by have := ab_via (z'.floor + dz) z' (Z + p.c); grind)
    (by rw [show dy - (p.b - p.b.floor) = p.b.floor + dy - p.b by grind]; exact d2.2.2)
  have := ab_via v (noise (corners p.field x'.floor p.b.floor z'.floor) dx dy dz) (p.field.at (X + p.a) p.b (Z + p.c))
  have e : gameMost = 117 := rfl
  rw [e] at n; grind

theorem at_kji (G : Field) (X Y Z : Rat) : G.kji.at Z Y X = G.at X Y Z := noise_kji ..

/-- the same for the shift in z, where the third number is 0 -/
theorem perlin_side {p : Perlin} (hp : p.Ok) {x y z X Y r v b : Rat} (h : samplePerlinf all p x y z v) (bx : ab x ≤ b) (bw : ab y ≤ b) (hb : b ≤ 16777215) (hz : z = 0)
    (hx : ab (x - X) ≤ r) (hy : ab (y - Y) ≤ r) :
    ab (v - p.field.jki.at (Y + p.b) p.c (X + p.a)) ≤ 117 * u + 13 / 2 * (r + (b + 257) * u2 + halfUnit) + 17 / 2 * halfUnit := by
  subst hz
  obtain ⟨x', h1, y', h2, z', h3, dx, h4, dy, h5, dz, h6, h7⟩ := h
  rw [wrap_id (by grind)] at h1 h2; rw [wrap_id (by decide +kernel)] at h3
  have ez : z' = p.c := h3.2 rfl
  subst ez
  have a0 : ab p.a ≤ 256 := by rw [ab_of_nonneg hp.a.1]; exact hp.a.2
  have b0 : ab p.b ≤ 256 := by rw [ab_of_nonneg hp.b.1]; exact hp.b.2
  have ex := place2 h1.1 hx (b := b + 256) (by have := ab_add x p.a; grind)
  have ey := place2 h2.1 hy (b := b + 256) (by have := ab_add y p.b; grind)
  have d1 := fromCell_off h4; have d2 := fromCell_off h5; have d3 := fromCell_off h6
  have n := game_off (g := p.corners x'.floor y'.floor p.c.floor) (fun _ _ _ => grad_two _) d1.1 d1.2.1 d2.1 d2.2.1 d3.1 d3.2.1 h7
  rw [noise_congr (g := p.corners x'.floor y'.floor p.c.floor) (h := corners p.field x'.floor y'.floor p.c.floor) (fun i hi j hj k hk => corners_field hp _ _ _ hi hj hk),
    ← noise_jki] at n
  have hf := p.field_two.jki
  have q := place_off hf (i := y'.floor) (k := x'.floor) (X := Y + p.b) (Y := p.c) (Z := X + p.a) (r := r + (b + 257) * u2 + halfUnit) (h := halfUnit)
    d2.1 d2.2.1 d3.1 d3.2.1 d1.1 d1.2.1 (by have := ab_via (y'.floor + dy) y' (Y + p.b); grind) (by have := ab_via (x'.floor + dx) x' (X + p.a); grind)
    (by rw [show dz - (p.c - p.c.floor) = p.c.floor + dz - p.c by grind]; exact d3.2.2)
  have := ab_via v (noise (corners p.field.jki y'.floor p.c.floor x'.floor) dy dz dx) (p.field.jki.at (Y + p.b) p.c (X + p.a))
  have e : gameMost = 117 := rfl
  rw [e] at n; grind

end MeasureProof
