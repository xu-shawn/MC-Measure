import MeasureProof.Bend

/-! # A polynomial in both directions

`fit_nodes` takes a noise at 5 x 5 nodes around the middle of a block. `through2` is the polynomial through those without rounding. `field_fit` says how far
it is from the noise if one direction alone is `ex` and the other one `ez` off, which Grid.lean says: `ex + ez + ex ez`. This is what the comment at
`OFF` in tile.c derives. -/

namespace MeasureProof

/-- the polynomial through the nodes `g j k`, where `k` counts along `x` and `j` along `z` -/
def through2 (g : Nat → Nat → Rat) (x z : Rat) : Rat := sum 5 fun j => sum 5 fun k => g j k * (lag k x * lag j z)

theorem through2_add (f g : Nat → Nat → Rat) (x z : Rat) : through2 (fun j k => f j k + g j k) x z = through2 f x z + through2 g x z := by
  unfold through2; rw [← sum_add]; refine sum_congr fun j _ => ?_; rw [← sum_add]; exact sum_congr fun k _ => by grind
theorem through2_mul (c : Rat) (g : Nat → Nat → Rat) (x z : Rat) : through2 (fun j k => c * g j k) x z = c * through2 g x z := by
  unfold through2; rw [← sum_mul]; refine sum_congr fun j _ => ?_; rw [← sum_mul]; exact sum_congr fun k _ => by grind
theorem through2_sum (n : Nat) (g : Nat → Nat → Nat → Rat) (x z : Rat) : through2 (fun j k => sum n fun i => g i j k) x z = sum n fun i => through2 (g i) x z := by
  unfold through2
  rw [sum_comm n 5 fun i j => sum 5 fun k => g i j k * (lag k x * lag j z)]
  refine sum_congr fun j _ => ?_
  rw [sum_comm n 5 fun i k => g i j k * (lag k x * lag j z)]
  exact sum_congr fun k _ => (sum_mul_right _ _ _).symm
theorem through2_prod (f g : Rat → Rat) (t s t' s' x z : Rat) :
    through2 (fun j k => f (t + s * ((k : Rat) - 2)) * g (t' + s' * ((j : Rat) - 2))) x z = through f t s x * through g t' s' z := by
  unfold through2 through
  rw [Rat.mul_comm, ← sum_prod]
  exact sum_congr fun j _ => sum_congr fun k _ => by grind
theorem through2_congr {f g : Nat → Nat → Rat} (h : ∀ j < 5, ∀ k < 5, f j k = g j k) (x z : Rat) : through2 f x z = through2 g x z :=
  sum_congr fun j hj => sum_congr fun k hk => by rw [h j hj k hk]

/-- the error for one product of two weights -/
def cross (f g : Rat → Rat) (t s t' s' x z : Rat) : Rat := f (t + s * x) * g (t' + s' * z) - through f t s x * through g t' s' z
theorem cross_le' (f g : Rat → Rat) (t s t' s' x z : Rat) : ab (cross f g t s t' s' x z) ≤
    ab (miss f t s x) * ab (g (t' + s' * z)) + ab (f (t + s * x)) * ab (miss g t' s' z) + ab (miss f t s x) * ab (miss g t' s' z) := by
  have e : cross f g t s t' s' x z = miss f t s x * g (t' + s' * z) + f (t + s * x) * miss g t' s' z - miss f t s x * miss g t' s' z := by unfold cross miss; grind
  rw [e, ← ab_mul, ← ab_mul, ← ab_mul]
  have := ab_sub (miss f t s x * g (t' + s' * z) + f (t + s * x) * miss g t' s' z) (miss f t s x * miss g t' s' z)
  have := ab_add (miss f t s x * g (t' + s' * z)) (f (t + s * x) * miss g t' s' z); grind

/-- the weights of line `l`, from the lattice cell of the middle node -/
def wl (l : Nat) (v : Rat) : Rat := wt (v + 1 - l)
def xl (l : Nat) (v : Rat) : Rat := xt (v + 1 - l)
def miss0 (t s x : Rat) : Rat := sum 4 fun l => ab (miss (wl l) t s x)
def miss1 (t s x : Rat) : Rat := sum 4 fun l => ab (miss (xl l) t s x)
theorem fault_two (t s x : Rat) : fault t s x = miss0 t s x + miss1 t s x := by unfold fault miss0 miss1 wl xl; rw [← sum_add]

/-- **The error of the polynomial on a plane** -/
theorem plane_fit {a b c : Nat → Nat → Rat} (hf : Fair a b c) {t s t' s' x z ex ez : Rat} (h0 : 0 ≤ t + s * x + 1) (h1 : t + s * x + 1 ≤ 3) (h2 : 0 ≤ t' + s' * z + 1) (h3 : t' + s' * z + 1 ≤ 3)
    (hx : fault t s x ≤ ex) (hz : fault t' s' z ≤ ez) :
    ab (plane 4 4 a b c (t + s * x + 1) (t' + s' * z + 1) - through2 (fun j k => plane 4 4 a b c (t + s * ((k : Rat) - 2) + 1) (t' + s' * ((j : Rat) - 2) + 1)) x z) ≤ ex + ez + ex * ez := by
  have e4 : ((4 : Nat) : Rat) = 4 := rfl
  have key : plane 4 4 a b c (t + s * x + 1) (t' + s' * z + 1) - through2 (fun j k => plane 4 4 a b c (t + s * ((k : Rat) - 2) + 1) (t' + s' * ((j : Rat) - 2) + 1)) x z =
      sum 4 fun i => sum 4 fun j => a i j * cross (xl i) (wl j) t s t' s' x z + b i j * cross (wl i) (xl j) t s t' s' x z + c i j * cross (wl i) (wl j) t s t' s' x z := by
    unfold plane
    rw [through2_sum, ← sum_sub]
    refine sum_congr fun i _ => ?_
    rw [through2_sum, ← sum_sub]
    refine sum_congr fun j _ => ?_
    have e : (fun j' k : Nat => a i j * (xt (t + s * ((k : Rat) - 2) + 1 - i) * wt (t' + s' * ((j' : Rat) - 2) + 1 - j)) + b i j * (wt (t + s * ((k : Rat) - 2) + 1 - i) * xt (t' + s' * ((j' : Rat) - 2) + 1 - j)) +
        c i j * (wt (t + s * ((k : Rat) - 2) + 1 - i) * wt (t' + s' * ((j' : Rat) - 2) + 1 - j))) =
        fun j' k : Nat => a i j * (xl i (t + s * ((k : Rat) - 2)) * wl j (t' + s' * ((j' : Rat) - 2))) + b i j * (wl i (t + s * ((k : Rat) - 2)) * xl j (t' + s' * ((j' : Rat) - 2))) +
        c i j * (wl i (t + s * ((k : Rat) - 2)) * wl j (t' + s' * ((j' : Rat) - 2))) := rfl
    rw [e, through2_add, through2_add, through2_mul, through2_mul, through2_mul, through2_prod, through2_prod, through2_prod]
    unfold cross; show a i j * (xl i (t + s * x) * wl j (t' + s' * z)) + b i j * (wl i (t + s * x) * xl j (t' + s' * z)) + c i j * (wl i (t + s * x) * wl j (t' + s' * z)) - _ = _
    grind
  rw [key]
  have wx := weights_sum (m := 4) (by omega) h0 (by rw [e4]; grind); have wz := weights_sum (m := 4) (by omega) h2 (by rw [e4]; grind)
  refine Rat.le_trans (ab_sum _ _) (Rat.le_trans (sum_le fun i _ => ab_sum _ _) (Rat.le_trans (sum_le fun i _ => sum_le (g := fun j =>
    (ab (miss (xl i) t s x) * ab (wl j (t' + s' * z)) + ab (xl i (t + s * x)) * ab (miss (wl j) t' s' z) + ab (miss (xl i) t s x) * ab (miss (wl j) t' s' z)) +
    (ab (miss (wl i) t s x) * ab (xl j (t' + s' * z)) + ab (wl i (t + s * x)) * ab (miss (xl j) t' s' z) + ab (miss (wl i) t s x) * ab (miss (xl j) t' s' z)) +
    1 / 2 * (ab (miss (wl i) t s x) * ab (wl j (t' + s' * z)) + ab (wl i (t + s * x)) * ab (miss (wl j) t' s' z) + ab (miss (wl i) t s x) * ab (miss (wl j) t' s' z))) fun j _ => ?_) ?_))
  · have t1 := ab_mul_le (hf.a i j) (cross_le' (xl i) (wl j) t s t' s' x z); have t2 := ab_mul_le (hf.b i j) (cross_le' (wl i) (xl j) t s t' s' x z)
    have t3 := ab_mul_le (hf.c i j) (cross_le' (wl i) (wl j) t s t' s' x z)
    have := ab_add (a i j * cross (xl i) (wl j) t s t' s' x z + b i j * cross (wl i) (xl j) t s t' s' x z) (c i j * cross (wl i) (wl j) t s t' s' x z)
    have := ab_add (a i j * cross (xl i) (wl j) t s t' s' x z) (b i j * cross (wl i) (xl j) t s t' s' x z); grind
  · simp only [sum_add, sum_mul, sum_mul_right]
    rw [fault_two] at hx hz
    change miss0 t s x + miss1 t s x ≤ ex at hx; change miss0 t' s' z + miss1 t' s' z ≤ ez at hz
    change (miss1 t s x * (sum 4 fun j => ab (wl j (t' + s' * z))) + (sum 4 fun j => ab (xl j (t + s * x))) * miss0 t' s' z + miss1 t s x * miss0 t' s' z) +
      (miss0 t s x * (sum 4 fun j => ab (xl j (t' + s' * z))) + (sum 4 fun j => ab (wl j (t + s * x))) * miss1 t' s' z + miss0 t s x * miss1 t' s' z) +
      1 / 2 * (miss0 t s x * (sum 4 fun j => ab (wl j (t' + s' * z))) + (sum 4 fun j => ab (wl j (t + s * x))) * miss0 t' s' z + miss0 t s x * miss0 t' s' z) ≤ _
    have pos : ∀ F : Nat → Rat, 0 ≤ sum 4 fun l => ab (F l) := fun F => sum_nonneg fun _ _ => ab_nonneg _
    have p1 : 0 ≤ miss0 t s x := pos _; have p2 : 0 ≤ miss1 t s x := pos _; have p3 : 0 ≤ miss0 t' s' z := pos _; have p4 : 0 ≤ miss1 t' s' z := pos _
    have q1 : (sum 4 fun j => ab (wl j (t + s * x))) ≤ 1 := wx.1
    have q2 : (sum 4 fun j => ab (xl j (t + s * x))) ≤ 1 / 2 := wx.2
    have q3 : (sum 4 fun j => ab (wl j (t' + s' * z))) ≤ 1 := wz.1
    have q4 : (sum 4 fun j => ab (xl j (t' + s' * z))) ≤ 1 / 2 := wz.2
    generalize miss0 t s x = m0 at *; generalize miss1 t s x = m1 at *; generalize miss0 t' s' z = n0 at *; generalize miss1 t' s' z = n1 at *
    generalize (sum 4 fun j => ab (wl j (t + s * x))) = A at *; generalize (sum 4 fun j => ab (xl j (t + s * x))) = B at *
    generalize (sum 4 fun j => ab (wl j (t' + s' * z))) = C at *; generalize (sum 4 fun j => ab (xl j (t' + s' * z))) = D at *
    have r1 := Rat.mul_le_mul_of_nonneg_left q3 p2; have r2 := Rat.mul_le_mul_of_nonneg_right q2 p3; have r3 := Rat.mul_le_mul_of_nonneg_left q4 p1; have r4 := Rat.mul_le_mul_of_nonneg_right q1 p4
    have r5 := Rat.mul_le_mul_of_nonneg_left q3 p1; have r6 := Rat.mul_le_mul_of_nonneg_right q1 p3
    have r7 := mul_le (show 0 ≤ m0 + m1 by grind) (show 0 ≤ ez by grind) hx hz
    have r8 := Rat.mul_nonneg p1 p3; have r9 := Rat.mul_nonneg p2 p4
    grind

/-- **The error of the polynomial for a noise.** `i k` is the lattice cell that the middle node is in, or a bit outside of -/
theorem field_fit {G : Field} (hG : G.Two) {i k : Int} {X Y Z s x z ex ez : Rat} (h0 : -(1 / 100) ≤ X - i) (h1 : X - i ≤ 101 / 100) (h2 : -(1 / 100) ≤ Z - k) (h3 : Z - k ≤ 101 / 100)
    (s0 : 0 ≤ s) (s1 : s ≤ 3 / 8) (x0 : ab x ≤ 2) (z0 : ab z ≤ 2) (hx : fault (X - i) s x ≤ ex) (hz : fault (Z - k) s z ≤ ez) :
    ab (G.at (X + s * x) Y (Z + s * z) - through2 (fun q p => G.at (X + s * ((p : Rat) - 2)) Y (Z + s * ((q : Rat) - 2))) x z) ≤ ex + ez + ex * ez := by
  have near : ∀ {y : Rat}, ab y ≤ 2 → -(3 / 4) ≤ s * y ∧ s * y ≤ 3 / 4 := by
    intro y hy
    have := ab_mul_le (show ab s ≤ 3 / 8 by rw [ab_of_nonneg s0]; exact s1) hy
    have := ab_le.1 this; constructor <;> grind
  have node : ∀ p : Nat, p < 5 → ab ((p : Rat) - 2) ≤ 2 := by
    intro p hp
    have a : (0 : Rat) ≤ p := by exact_mod_cast Nat.zero_le p
    have b : (p : Rat) ≤ 4 := by exact_mod_cast (by omega : p ≤ 4)
    rw [ab_le]; constructor <;> grind
  have nx := near x0; have nz := near z0
  rw [through2_congr (g := fun q p => G.near Y i k (X - i + s * ((p : Rat) - 2) + 1) (Z - k + s * ((q : Rat) - 2) + 1)) (fun q hq p hp => by
    have a := near (node p hp); have b := near (node q hq)
    rw [field_near G Y (i := i) (k := k) (by grind) (by grind) (by grind) (by grind), show X + s * ((p : Rat) - 2) - i + 1 = X - i + s * ((p : Rat) - 2) + 1 by grind,
      show Z + s * ((q : Rat) - 2) - k + 1 = Z - k + s * ((q : Rat) - 2) + 1 by grind]),
    field_near G Y (i := i) (k := k) (by grind) (by grind) (by grind) (by grind), show X + s * x - i + 1 = X - i + s * x + 1 by grind, show Z + s * z - k + 1 = Z - k + s * z + 1 by grind]
  exact plane_fit (fair_around hG Y i k) (by grind) (by grind) (by grind) (by grind) hx hz

end MeasureProof
