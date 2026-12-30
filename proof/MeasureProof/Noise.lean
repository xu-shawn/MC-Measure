import MeasureProof.Poly

/-! # A Perlin noise and how high it can be

`noise` is what `samplePerlinf` in cubiomes calculates, without any rounding. Every lattice point has one of 16 gradients that a table of random
bytes picks (`grads` in `GRAD`). Nothing here depends on which.

`noise_le`: a noise of amplitude 1 is never over `PERLIN_MAX` = 1.0364. -/

namespace MeasureProof

/-! ## The way between two lattice points -/

/-- `smoothstepf` and `FADE` -/
def fade (t : Rat) : Rat := t * t * t * (t * (t * 6 - 15) + 10)

theorem fade_refl (t : Rat) : fade (1 - t) = 1 - fade t := by unfold fade; grind
theorem fade_mid (t : Rat) : fade t = 1 / 2 + (t - 1 / 2) * (15 / 8 - 5 * ((t - 1 / 2) * (t - 1 / 2)) + 6 * ((t - 1 / 2) * (t - 1 / 2) * ((t - 1 / 2) * (t - 1 / 2)))) := by
  unfold fade; grind

theorem fade_nonneg {t : Rat} (h0 : 0 ≤ t) : 0 ≤ fade t := by
  have h := sq_nonneg (t * 12 - 15)
  have h1 : fade t = t * t * t * ((t * 12 - 15) * (t * 12 - 15) / 24 + 15 / 24) := by unfold fade; grind
  rw [h1]; exact Rat.mul_nonneg (mul_nonneg3 h0 h0 h0) (by grind)

theorem fade_le {t : Rat} (h1 : t ≤ 1) : fade t ≤ 1 := by
  have := fade_nonneg (t := 1 - t) (by grind); rw [fade_refl] at this; grind

theorem fade_half {t : Rat} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) : fade t ≤ 1 / 2 := by
  have h2 : (t - 1 / 2) * (t - 1 / 2) ≤ 1 / 4 := by
    have := Rat.mul_nonneg h0 (show 0 ≤ 1 - t by grind); grind
  have h3 := sq_nonneg ((t - 1 / 2) * (t - 1 / 2))
  have := Rat.mul_nonneg (show 0 ≤ 1 / 2 - t by grind) (show 0 ≤ 15 / 8 - 5 * ((t - 1 / 2) * (t - 1 / 2)) + 6 * ((t - 1 / 2) * (t - 1 / 2) * ((t - 1 / 2) * (t - 1 / 2))) by grind)
  rw [fade_mid]; grind

/-! ## Gradients -/

/-- the table in `gradDotf` and `GRAD` -/
def grads : List (Int × Int × Int) := [
  (1, 1, 0), (-1, 1, 0), (1, -1, 0), (-1, -1, 0), (1, 0, 1), (-1, 0, 1), (1, 0, -1), (-1, 0, -1),
  (0, 1, 1), (0, -1, 1), (0, 1, -1), (0, -1, -1), (1, 1, 0), (0, -1, 1), (-1, 1, 0), (0, -1, -1)]

structure Vec where
  x : Rat
  y : Rat
  z : Rat

/-- the gradient for a byte -/
def grad (h : Nat) : Vec := let g := grads.getD (h % 16) (0, 0, 0); ⟨g.1, g.2.1, g.2.2⟩

/-- `gradDotf` -/
def Vec.dot (g : Vec) (x y z : Rat) : Rat := g.x * x + g.y * y + g.z * z

/-- two of the numbers in a gradient are 1 or -1 and the other one is 0 -/
def Vec.Two (g : Vec) : Prop :=
  (ab g.x = 1 ∧ ab g.y = 1 ∧ g.z = 0) ∨ (ab g.x = 1 ∧ g.y = 0 ∧ ab g.z = 1) ∨ (g.x = 0 ∧ ab g.y = 1 ∧ ab g.z = 1)

instance (g : Vec) : Decidable g.Two := by unfold Vec.Two; infer_instance

theorem grad_two (h : Nat) : (grad h).Two := by
  have all : ∀ k < 16, (grad k).Two := by decide +kernel
  have : grad h = grad (h % 16) := by unfold grad; rw [Nat.mod_mod]
  rw [this]; exact all _ (Nat.mod_lt _ (by decide))

/-- the two largest of three numbers -/
def two (a b c : Rat) : Rat := a + b + c - min a (min b c)

theorem two_ge (a b c : Rat) : a + b ≤ two a b c ∧ a + c ≤ two a b c ∧ b + c ≤ two a b c := by
  unfold two
  rcases min_cases b c with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases min_cases a (min b c) with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h4] <;> rw [h2] at * <;> grind

/-- the most that a gradient can give -/
theorem Vec.Two.dot_le {g : Vec} (h : g.Two) (x y z : Rat) : ab (g.dot x y z) ≤ two (ab x) (ab y) (ab z) := by
  have ht := two_ge (ab x) (ab y) (ab z)
  have t1 := ab_add (g.x * x + g.y * y) (g.z * z)
  have t2 := ab_add (g.x * x) (g.y * y)
  rw [ab_mul, ab_mul] at t2
  rw [ab_mul] at t1
  unfold Vec.dot
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> (try rw [h1] at t2) <;> (try rw [h2] at t2) <;> (try rw [h3] at t1) <;> (try rw [ab_zero] at *) <;> grind

/-! ## The noise in a lattice cell -/

/-- the gradients at the 8 corners of a lattice cell: `g i j k` is for x + i, y + j, z + k -/
abbrev Corners := Nat → Nat → Nat → Vec

/-- `mixf` -/
def lerp (t a b : Rat) : Rat := a + t * (b - a)
theorem lerp_eq (t a b : Rat) : lerp t a b = (1 - t) * a + t * b := by unfold lerp; grind

/-- the noise at the place x y z in the cell -/
def noise (g : Corners) (x y z : Rat) : Rat :=
  let v := fun k (z1 : Rat) => lerp (fade y)
    (lerp (fade x) ((g 0 0 k).dot x y z1) ((g 1 0 k).dot (x - 1) y z1))
    (lerp (fade x) ((g 0 1 k).dot x (y - 1) z1) ((g 1 1 k).dot (x - 1) (y - 1) z1))
  lerp (fade z) (v 0 z) (v 1 (z - 1))

/-- the most that it can be -/
def high (x y z : Rat) : Rat :=
  let v := fun z1 : Rat => lerp (fade y) (lerp (fade x) (two x y z1) (two (1 - x) y z1)) (lerp (fade x) (two x (1 - y) z1) (two (1 - x) (1 - y) z1))
  lerp (fade z) (v z) (v (1 - z))

theorem ab_lerp {t a b a' b' : Rat} (h0 : 0 ≤ t) (h1 : t ≤ 1) (ha : ab a ≤ a') (hb : ab b ≤ b') : ab (lerp t a b) ≤ lerp t a' b' := by
  rw [lerp_eq, lerp_eq]
  have := ab_add ((1 - t) * a) (t * b)
  rw [ab_mul_nonneg h0, ab_mul_nonneg (show 0 ≤ 1 - t by grind)] at this
  have := Rat.mul_le_mul_of_nonneg_left ha (show 0 ≤ 1 - t by grind)
  have := Rat.mul_le_mul_of_nonneg_left hb h0
  grind

theorem noise_high {g : Corners} (hg : ∀ i j k, (g i j k).Two) {x y z : Rat} (x0 : 0 ≤ x) (x1 : x ≤ 1) (y0 : 0 ≤ y) (y1 : y ≤ 1) (z0 : 0 ≤ z) (z1 : z ≤ 1) :
    ab (noise g x y z) ≤ high x y z := by
  have e : ∀ {t : Rat}, 0 ≤ t → ab t = t := ab_of_nonneg
  have e' : ∀ {t : Rat}, t ≤ 1 → ab (t - 1) = 1 - t := fun h => by rw [ab_of_nonpos (by grind)]; grind
  have fx := fade_nonneg x0; have fx' := fade_le x1
  have fy := fade_nonneg y0; have fy' := fade_le y1
  have fz := fade_nonneg z0; have fz' := fade_le z1
  have d : ∀ i j k (x y z : Rat), ab ((g i j k).dot x y z) ≤ two (ab x) (ab y) (ab z) := fun i j k x y z => (hg i j k).dot_le x y z
  unfold noise high
  refine ab_lerp fz fz' (ab_lerp fy fy' (ab_lerp fx fx' ?_ ?_) (ab_lerp fx fx' ?_ ?_)) (ab_lerp fy fy' (ab_lerp fx fx' ?_ ?_) (ab_lerp fx fx' ?_ ?_))
  all_goals refine Rat.le_trans (d ..) ?_
  all_goals simp only [e x0, e y0, e z0, e' x1, e' y1, e' z1]
  all_goals exact Rat.le_refl

/-! ## The highest value

`high` stays the same when x, y and z are swapped or turned around, so they can be taken as `x ≤ y ≤ z ≤ 1/2`. Then it is known which of
three distances is the shortest at each corner. -/

theorem two_swap1 (a b c : Rat) : two a b c = two b a c := by
  unfold two
  rcases min_cases b c with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases min_cases a (min b c) with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    rcases min_cases a c with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> rcases min_cases b (min a c) with ⟨h7, h8⟩ | ⟨h7, h8⟩ <;> rw [h4, h8] <;> rw [h2] at * <;> rw [h6] at * <;> grind

theorem two_swap2 (a b c : Rat) : two a b c = two a c b := by
  unfold two
  rcases min_cases b c with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases min_cases c b with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> rw [h2, h6] <;> try grind
  all_goals rw [show b = c by grind]

theorem two_eq {a b c : Rat} (h1 : a ≤ b) (h2 : a ≤ c) : two a b c = b + c := by
  unfold two
  rcases min_cases b c with ⟨_, h4⟩ | ⟨_, h4⟩ <;> rw [h4]
  · rw [min_left h1]; grind
  · rw [min_left h2]; grind

theorem high_swap1 (x y z : Rat) : high x y z = high y x z := by
  unfold high; simp only [lerp_eq]
  rw [two_swap1 x y z, two_swap1 (1 - x) y z, two_swap1 x (1 - y) z, two_swap1 (1 - x) (1 - y) z,
    two_swap1 x y (1 - z), two_swap1 (1 - x) y (1 - z), two_swap1 x (1 - y) (1 - z), two_swap1 (1 - x) (1 - y) (1 - z)]
  grind

theorem high_swap2 (x y z : Rat) : high x y z = high x z y := by
  unfold high; simp only [lerp_eq]
  rw [two_swap2 x y z, two_swap2 (1 - x) y z, two_swap2 x (1 - y) z, two_swap2 (1 - x) (1 - y) z,
    two_swap2 x y (1 - z), two_swap2 (1 - x) y (1 - z), two_swap2 x (1 - y) (1 - z), two_swap2 (1 - x) (1 - y) (1 - z)]
  grind

theorem high_turn (x y z : Rat) : high (1 - x) y z = high x y z := by
  unfold high; simp only [lerp_eq]
  rw [fade_refl, show 1 - (1 - x) = x by grind, show 1 - (1 - fade x) = fade x by grind]
  grind

/-- `PERLIN_MAX`, 1.0364f -/
def perlinMax : Rat := 8693953 / 8388608

/-- `1/2 + y + t - 2 t y + s (1 - x - (1 - t) y - t / 2)`, for the fades s and t of x and y -/
noncomputable def highest : Pe :=
  let f := fun e : Pe => ((e.mul e).mul e).mul ((e.mul ((e.mul (.num 6 0 1)).sub (.num 15 0 1))).add (.num 10 0 1))
  let s := f .x
  let t := f .y
  (((Pe.num 1 0 2).add ((Pe.y.add t).sub ((Pe.num 2 0 1).mul (t.mul .y))))).add
    (s.mul ((((Pe.num 1 0 1).sub .x).sub (((Pe.num 1 0 1).sub t).mul .y)).sub ((Pe.num 1 0 2).mul t)))

theorem highest_le {x y : Rat} (x0 : 0 ≤ x) (x1 : x ≤ 1 / 2) (y0 : 0 ≤ y) (y1 : y ≤ 1 / 2) : highest.val x y ≤ perlinMax := by
  have h : Pe.small 512 512 8693953 8388608 20 8 8 [highest] = true := by decide +kernel
  have h1 := Pe.small_spec h x0 (by grind) y0 (by grind)
  have h2 := le_ab (highest.val x y)
  have h3 : Pe.total [highest] x y = ab (highest.val x y) + 0 := rfl
  have h4 : ((8693953 : Nat) : Rat) / (8388608 : Nat) = perlinMax := by decide +kernel
  rw [h3, h4] at h1; grind

theorem high_sorted {x y z : Rat} (x0 : 0 ≤ x) (h1 : x ≤ y) (h2 : y ≤ z) (h3 : z ≤ 1 / 2) : high x y z ≤ perlinMax := by
  have h := highest_le x0 (by grind) (show 0 ≤ y by grind) (by grind)
  have e1 : two x y z = y + z := two_eq (by grind) (by grind)
  have e2 : two x (1 - y) z = 1 - y + z := two_eq (by grind) (by grind)
  have e3 : two x y (1 - z) = y + (1 - z) := two_eq (by grind) (by grind)
  have e4 : two x (1 - y) (1 - z) = 1 - y + (1 - z) := two_eq (by grind) (by grind)
  have e5 : two (1 - x) y z = 1 - x + z := by rw [two_swap1]; exact two_eq (by grind) (by grind)
  have e6 : two (1 - x) y (1 - z) = 1 - x + (1 - z) := by rw [two_swap1]; exact two_eq (by grind) (by grind)
  have e7 : two (1 - x) (1 - y) z = 1 - x + (1 - y) := by rw [two_swap2, two_swap1]; exact two_eq (by grind) (by grind)
  have e8 : two (1 - x) (1 - y) (1 - z) = 1 - x + (1 - y) := by rw [two_swap2, two_swap1]; exact two_eq (by grind) (by grind)
  have fx := fade_half x0 (by grind); have fx' := fade_nonneg x0
  have fy := fade_half (t := y) (by grind) (by grind); have fy' := fade_nonneg (t := y) (by grind)
  have fz := fade_half (t := z) (by grind) (by grind)
  have p : fade x * fade y ≤ 1 := by have := mul_le fx' (show (0 : Rat) ≤ 1 / 2 by grind) fx fy; grind
  -- the part with z is at most 1/2
  have q := Rat.mul_nonneg (show 0 ≤ 1 - fade x * fade y by grind) (Rat.mul_nonneg (show 0 ≤ 1 / 2 - z by grind) (show 0 ≤ 1 / 2 - fade z by grind))
  have e : highest.val x y = 1 / 2 + (y + fade y - 2 * (fade y * y)) + fade x * (1 - x - (1 - fade y) * y - 1 / 2 * fade y) := by
    show (((1 : Nat) : Rat) - (0 : Nat)) / (2 : Nat) + _ + _ = _
    simp only [Pe.val, fade]
    have c1 : ((1 : Nat) : Rat) = 1 := rfl; have c0 : ((0 : Nat) : Rat) = 0 := rfl; have c2 : ((2 : Nat) : Rat) = 2 := rfl
    have c6 : ((6 : Nat) : Rat) = 6 := rfl; have c15 : ((15 : Nat) : Rat) = 15 := rfl; have c10 : ((10 : Nat) : Rat) = 10 := rfl
    rw [c0, c1, c2, c6, c10, c15]
    grind
  rw [e] at h
  unfold high
  simp only [lerp_eq]
  rw [e1, e2, e3, e4, e5, e6, e7, e8]
  generalize fade x = s at *; generalize fade y = t at *; generalize fade z = r at *
  grind

theorem high_le {x y z : Rat} (x0 : 0 ≤ x) (x1 : x ≤ 1) (y0 : 0 ≤ y) (y1 : y ≤ 1) (z0 : 0 ≤ z) (z1 : z ≤ 1) : high x y z ≤ perlinMax := by
  have sorted : ∀ {x y z : Rat}, 0 ≤ x → x ≤ 1 / 2 → 0 ≤ y → y ≤ 1 / 2 → 0 ≤ z → z ≤ 1 / 2 → high x y z ≤ perlinMax := by
    intro x y z x0 x1 y0 y1 z0 z1
    rcases Rat.le_total (a := x) (b := y) with h1 | h1 <;> rcases Rat.le_total (a := y) (b := z) with h2 | h2 <;> rcases Rat.le_total (a := x) (b := z) with h3 | h3
    · exact high_sorted x0 h1 h2 z1
    · exact high_sorted x0 h1 h2 z1
    · rw [high_swap2]; exact high_sorted x0 h3 h2 y1
    · rw [high_swap2, high_swap1]; exact high_sorted z0 h3 h1 y1
    · rw [high_swap1]; exact high_sorted y0 h1 h3 z1
    · rw [high_swap1, high_swap2]; exact high_sorted y0 h2 h3 x1
    · rw [high_swap2, high_swap1, high_swap2]; exact high_sorted z0 h2 h1 x1
    · rw [high_swap2, high_swap1, high_swap2]; exact high_sorted z0 h2 h1 x1
  have half : ∀ {t : Rat}, 0 ≤ t → t ≤ 1 → ∃ t', 0 ≤ t' ∧ t' ≤ 1 / 2 ∧ (t = t' ∨ t = 1 - t') := by
    intro t h0 h1
    rcases Rat.le_total (a := t) (b := 1 / 2) with h | h
    · exact ⟨t, h0, h, Or.inl rfl⟩
    · exact ⟨1 - t, by grind, by grind, Or.inr (by grind)⟩
  obtain ⟨x', a0, a1, hx⟩ := half x0 x1
  obtain ⟨y', b0, b1, hy⟩ := half y0 y1
  obtain ⟨z', c0, c1, hz⟩ := half z0 z1
  have ex : ∀ y z, high x y z = high x' y z := by
    intro y z; rcases hx with h | h <;> rw [h]; exact high_turn ..
  have ey : ∀ x z, high x y z = high x y' z := by
    intro x z; rcases hy with h | h <;> rw [h]; rw [high_swap1, high_turn, high_swap1]
  have ez : ∀ x y, high x y z = high x y z' := by
    intro x y; rcases hz with h | h <;> rw [h]; rw [high_swap2, high_swap1, high_turn, high_swap1, high_swap2]
  rw [ex, ey, ez]; exact sorted a0 a1 b0 b1 c0 c1

/-- **A noise of amplitude 1 is at most `PERLIN_MAX`** -/
theorem noise_le {g : Corners} (hg : ∀ i j k, (g i j k).Two) {x y z : Rat} (x0 : 0 ≤ x) (x1 : x ≤ 1) (y0 : 0 ≤ y) (y1 : y ≤ 1) (z0 : 0 ≤ z) (z1 : z ≤ 1) :
    ab (noise g x y z) ≤ perlinMax := Rat.le_trans (noise_high hg x0 x1 y0 y1 z0 z1) (high_le x0 x1 y0 y1 z0 z1)

end MeasureProof
