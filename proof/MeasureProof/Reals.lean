/-! # Absolute values, sums and slopes of rational numbers

All numbers in the noises are fractions, so everything here is about `Rat`. -/

namespace MeasureProof

/-! ## Absolute values -/

def ab (x : Rat) : Rat := if 0 ≤ x then x else -x

theorem ab_nonneg (x : Rat) : 0 ≤ ab x := by unfold ab; split <;> grind
theorem ab_of_nonneg {x : Rat} (h : 0 ≤ x) : ab x = x := by unfold ab; grind
theorem ab_of_nonpos {x : Rat} (h : x ≤ 0) : ab x = -x := by unfold ab; split <;> grind
theorem ab_neg (x : Rat) : ab (-x) = ab x := by unfold ab; split <;> split <;> grind
theorem ab_zero : ab 0 = 0 := by unfold ab; grind
theorem le_ab (x : Rat) : x ≤ ab x := by unfold ab; split <;> grind
theorem neg_le_ab (x : Rat) : -x ≤ ab x := by unfold ab; split <;> grind
theorem ab_le {x b : Rat} : ab x ≤ b ↔ -b ≤ x ∧ x ≤ b := by unfold ab; split <;> constructor <;> grind
theorem ab_add (x y : Rat) : ab (x + y) ≤ ab x + ab y := by unfold ab; split <;> split <;> split <;> grind
theorem ab_sub (x y : Rat) : ab (x - y) ≤ ab x + ab y := by unfold ab; split <;> split <;> split <;> grind
theorem ab_sub_comm (x y : Rat) : ab (x - y) = ab (y - x) := by unfold ab; split <;> split <;> grind
/-- by way of another number -/
theorem ab_via (x y z : Rat) : ab (x - z) ≤ ab (x - y) + ab (y - z) := by unfold ab; split <;> split <;> split <;> grind

theorem mul_le {a b c d : Rat} (ha : 0 ≤ a) (hd : 0 ≤ d) (h : a ≤ b) (h' : c ≤ d) : a * c ≤ b * d :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h' ha) (Rat.mul_le_mul_of_nonneg_right h hd)

theorem le_of_mul_le {c a b : Rat} (hc : 0 < c) (h : c * a ≤ c * b) : a ≤ b := by
  have := Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt (Rat.inv_pos.2 hc))
  rwa [← Rat.mul_assoc, ← Rat.mul_assoc, Rat.inv_mul_cancel _ (by grind), Rat.one_mul, Rat.one_mul] at this

theorem ab_mul (x y : Rat) : ab (x * y) = ab x * ab y := by
  rcases Rat.le_total (a := 0) (b := x) with hx | hx <;> rcases Rat.le_total (a := 0) (b := y) with hy | hy
  · rw [ab_of_nonneg hx, ab_of_nonneg hy, ab_of_nonneg (Rat.mul_nonneg hx hy)]
  · have := Rat.mul_nonneg hx (show 0 ≤ -y by grind)
    rw [ab_of_nonneg hx, ab_of_nonpos hy, ab_of_nonpos (by grind)]; grind
  · have := Rat.mul_nonneg (show 0 ≤ -x by grind) hy
    rw [ab_of_nonpos hx, ab_of_nonneg hy, ab_of_nonpos (by grind)]; grind
  · have := Rat.mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -y by grind)
    rw [ab_of_nonpos hx, ab_of_nonpos hy, ab_of_nonneg (by grind)]; grind

theorem ab_mul_le {x y a b : Rat} (hx : ab x ≤ a) (hy : ab y ≤ b) : ab (x * y) ≤ a * b := by
  rw [ab_mul]; exact mul_le (ab_nonneg x) (Rat.le_trans (ab_nonneg y) hy) hx hy

theorem ab_mul_nonneg {x y : Rat} (h : 0 ≤ x) : ab (x * y) = x * ab y := by rw [ab_mul, ab_of_nonneg h]

theorem mul_nonneg3 {x y z : Rat} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ x * y * z := Rat.mul_nonneg (Rat.mul_nonneg hx hy) hz

theorem sq_nonneg (x : Rat) : 0 ≤ x * x := by
  rcases Rat.le_total (a := 0) (b := x) with h | h
  · exact Rat.mul_nonneg h h
  · have := Rat.mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -x by grind); grind

theorem min_cases (a b : Rat) : (a ≤ b ∧ min a b = a) ∨ (b ≤ a ∧ min a b = b) := by
  have h : min a b = if a ≤ b then a else b := rfl
  rw [h]; split <;> grind

theorem min_left {a b : Rat} (h : a ≤ b) : min a b = a := by rcases min_cases a b with h1 | h1 <;> grind
theorem min_right {a b : Rat} (h : b ≤ a) : min a b = b := by rcases min_cases a b with h1 | h1 <;> grind

/-- between two numbers -/
theorem mix_le {t a b m : Rat} (h0 : 0 ≤ t) (h1 : t ≤ 1) (ha : a ≤ m) (hb : b ≤ m) : (1 - t) * a + t * b ≤ m := by
  have h2 := Rat.mul_le_mul_of_nonneg_left ha (show 0 ≤ 1 - t by grind)
  have h3 := Rat.mul_le_mul_of_nonneg_left hb h0
  grind

theorem ab_mix_le {t a b m : Rat} (h0 : 0 ≤ t) (h1 : t ≤ 1) (ha : ab a ≤ m) (hb : ab b ≤ m) : ab ((1 - t) * a + t * b) ≤ m := by
  rw [ab_le] at *
  constructor
  · have := mix_le h0 h1 (show -a ≤ m by grind) (show -b ≤ m by grind); grind
  · exact mix_le h0 h1 ha.2 hb.2

/-! ## Sums -/

/-- `f 0 + f 1 + ... + f (n - 1)` -/
def sum : Nat → (Nat → Rat) → Rat
  | 0, _ => 0
  | n + 1, f => sum n f + f n

theorem sum_congr {n : Nat} {f g : Nat → Rat} (h : ∀ i < n, f i = g i) : sum n f = sum n g := by
  induction n with
  | zero => rfl
  | succ n ih => unfold sum; rw [ih fun i hi => h i (by omega), h n (by omega)]

theorem sum_add (n : Nat) (f g : Nat → Rat) : (sum n fun i => f i + g i) = sum n f + sum n g := by
  induction n with
  | zero => unfold sum; grind
  | succ n ih => unfold sum; rw [ih]; grind

theorem sum_sub (n : Nat) (f g : Nat → Rat) : (sum n fun i => f i - g i) = sum n f - sum n g := by
  induction n with
  | zero => unfold sum; grind
  | succ n ih => unfold sum; rw [ih]; grind

theorem sum_mul (n : Nat) (c : Rat) (f : Nat → Rat) : (sum n fun i => c * f i) = c * sum n f := by
  induction n with
  | zero => unfold sum; grind
  | succ n ih => unfold sum; rw [ih]; grind

theorem sum_mul_right (n : Nat) (c : Rat) (f : Nat → Rat) : (sum n fun i => f i * c) = sum n f * c := by
  induction n with
  | zero => unfold sum; grind
  | succ n ih => unfold sum; rw [ih]; grind

theorem sum_zero (n : Nat) : (sum n fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => unfold sum; rw [ih]; grind

theorem sum_le {n : Nat} {f g : Nat → Rat} (h : ∀ i < n, f i ≤ g i) : sum n f ≤ sum n g := by
  induction n with
  | zero => unfold sum; grind
  | succ n ih => unfold sum; have := ih fun i hi => h i (by omega); have := h n (by omega); grind

theorem sum_nonneg {n : Nat} {f : Nat → Rat} (h : ∀ i < n, 0 ≤ f i) : 0 ≤ sum n f := by
  have := sum_le (f := fun _ => 0) h; rwa [sum_zero] at this

theorem ab_sum (n : Nat) (f : Nat → Rat) : ab (sum n f) ≤ sum n fun i => ab (f i) := by
  induction n with
  | zero => unfold sum; rw [ab_zero]; grind
  | succ n ih => unfold sum; have := ab_add (sum n f) (f n); grind

theorem sum_comm (n m : Nat) (f : Nat → Nat → Rat) : (sum n fun i => sum m fun j => f i j) = sum m fun j => sum n fun i => f i j := by
  induction n with
  | zero => simp only [sum]; rw [sum_zero]
  | succ n ih => simp only [sum]; rw [ih, sum_add]

/-- one after the other -/
theorem sum_split (n k : Nat) (f : Nat → Rat) : sum (n + k) f = sum n f + sum k fun i => f (n + i) := by
  induction k with
  | zero => simp only [Nat.add_zero, sum]; grind
  | succ k ih => rw [← Nat.add_assoc]; simp only [sum]; rw [ih]; grind

/-- a sum with products of one number that depends on `i` and one that depends on `j` -/
theorem sum_prod (n m : Nat) (f g : Nat → Rat) : (sum n fun i => sum m fun j => f i * g j) = sum n f * sum m g := by
  rw [← sum_mul_right]; exact sum_congr fun i _ => sum_mul m (f i) g

/-! ## Slopes

`f' u` is the slope of `f` at `u`, for all `u` from `a` to `b`. The rest is at most a constant times the square of the distance,
which is so for all polynomials. -/

def Slope (a b : Rat) (f f' : Rat → Rat) : Prop :=
  ∃ K : Rat, 0 ≤ K ∧ (∀ u, a ≤ u → u ≤ b → ab (f u) ≤ K ∧ ab (f' u) ≤ K) ∧
    ∀ u v, a ≤ u → u ≤ b → a ≤ v → v ≤ b → ab (f v - f u - f' u * (v - u)) ≤ K * ((v - u) * (v - u))

variable {a b : Rat} {f f' g g' : Rat → Rat}

theorem Slope.const (c : Rat) : Slope a b (fun _ => c) fun _ => 0 :=
  ⟨ab c, ab_nonneg c, fun u _ _ => ⟨Rat.le_refl, by rw [ab_zero]; exact ab_nonneg c⟩, fun u v _ _ _ _ => by
    rw [show c - c - 0 * (v - u) = 0 by grind, ab_zero]; exact Rat.mul_nonneg (ab_nonneg c) (sq_nonneg _)⟩

theorem Slope.id : Slope a b (fun u => u) fun _ => 1 := by
  have ha := ab_nonneg a; have hb := ab_nonneg b
  refine ⟨ab a + ab b + 1, by grind, fun u h1 h2 => ⟨?_, by rw [ab_of_nonneg (show (0 : Rat) ≤ 1 by decide)]; grind⟩, fun u v _ _ _ _ => ?_⟩
  · have := neg_le_ab a; have := le_ab b; rw [ab_le]; grind
  · rw [show v - u - 1 * (v - u) = 0 by grind, ab_zero]; exact Rat.mul_nonneg (by grind) (sq_nonneg _)

theorem Slope.add (hf : Slope a b f f') (hg : Slope a b g g') : Slope a b (fun u => f u + g u) fun u => f' u + g' u := by
  obtain ⟨K, k0, k1, k2⟩ := hf; obtain ⟨M, m0, m1, m2⟩ := hg
  refine ⟨K + M, by grind, fun u h1 h2 => ?_, fun u v h1 h2 h3 h4 => ?_⟩
  · have := k1 u h1 h2; have := m1 u h1 h2; have := ab_add (f u) (g u); have := ab_add (f' u) (g' u); grind
  · have h5 := k2 u v h1 h2 h3 h4; have h6 := m2 u v h1 h2 h3 h4
    have h7 := ab_add (f v - f u - f' u * (v - u)) (g v - g u - g' u * (v - u))
    rw [show f v + g v - (f u + g u) - (f' u + g' u) * (v - u) = (f v - f u - f' u * (v - u)) + (g v - g u - g' u * (v - u)) by grind]
    grind

theorem Slope.mul (hf : Slope a b f f') (hg : Slope a b g g') (hab : a ≤ b) : Slope a b (fun u => f u * g u) fun u => f' u * g u + f u * g' u := by
  obtain ⟨K, k0, k1, k2⟩ := hf; obtain ⟨M, m0, m1, m2⟩ := hg
  have hKM := Rat.mul_nonneg k0 m0
  have hd := Rat.mul_nonneg hKM (show 0 ≤ b - a by grind)
  have hw := Rat.mul_nonneg hd (show 0 ≤ b - a by grind)
  -- f v g v - f u g u - .. = rf g v + (f u + f' u d) rg + f' u g' u d^2
  refine ⟨4 * (K * M) + K * M * (b - a), by grind, fun u h1 h2 => ?_, fun u v h1 h2 h3 h4 => ?_⟩
  · have h := k1 u h1 h2; have h' := m1 u h1 h2
    have e1 := ab_mul_le h.1 h'.1; have e2 := ab_mul_le h.2 h'.1; have e3 := ab_mul_le h.1 h'.2
    have e4 := ab_add (f' u * g u) (f u * g' u)
    grind
  · have hu := k1 u h1 h2; have hu' := m1 u h1 h2; have hv' := m1 v h3 h4
    have h5 := k2 u v h1 h2 h3 h4; have h6 := m2 u v h1 h2 h3 h4
    have e1 := ab_mul_le h5 hv'.1
    have e2 := ab_mul_le hu.1 h6
    have e3 := ab_mul_le hu.2 h6
    have e4 := ab_mul_le hu.2 hu'.2
    have sq := sq_nonneg (v - u)
    have e5 : ab (f' u * g' u * ((v - u) * (v - u))) ≤ K * M * ((v - u) * (v - u)) := by
      rw [ab_mul, ab_of_nonneg sq]; exact Rat.mul_le_mul_of_nonneg_right e4 sq
    have e6 : ab ((v - u) * (f' u * (g v - g u - g' u * (v - u)))) ≤ (b - a) * (K * (M * ((v - u) * (v - u)))) :=
      ab_mul_le (by rw [ab_le]; grind) e3
    rw [show f v * g v - f u * g u - (f' u * g u + f u * g' u) * (v - u) =
      ((f v - f u - f' u * (v - u)) * g v + f u * (g v - g u - g' u * (v - u))) +
      (f' u * g' u * ((v - u) * (v - u)) + (v - u) * (f' u * (g v - g u - g' u * (v - u)))) by grind]
    have t1 := ab_add ((f v - f u - f' u * (v - u)) * g v + f u * (g v - g u - g' u * (v - u))) (f' u * g' u * ((v - u) * (v - u)) + (v - u) * (f' u * (g v - g u - g' u * (v - u))))
    have t2 := ab_add ((f v - f u - f' u * (v - u)) * g v) (f u * (g v - g u - g' u * (v - u)))
    have t3 := ab_add (f' u * g' u * ((v - u) * (v - u))) ((v - u) * (f' u * (g v - g u - g' u * (v - u))))
    have p := Rat.mul_nonneg hKM sq
    grind

theorem Slope.congr (hf : Slope a b f f') (h : ∀ u, a ≤ u → u ≤ b → f u = g u) (h' : ∀ u, a ≤ u → u ≤ b → f' u = g' u) : Slope a b g g' := by
  obtain ⟨K, k0, k1, k2⟩ := hf
  refine ⟨K, k0, fun u h1 h2 => by rw [← h u h1 h2, ← h' u h1 h2]; exact k1 u h1 h2, fun u v h1 h2 h3 h4 => ?_⟩
  rw [← h u h1 h2, ← h v h3 h4, ← h' u h1 h2]; exact k2 u v h1 h2 h3 h4

theorem Slope.smul (hf : Slope a b f f') (c : Rat) (hab : a ≤ b) : Slope a b (fun u => c * f u) fun u => c * f' u :=
  ((Slope.const c).mul hf hab).congr (fun _ _ _ => rfl) fun u _ _ => by grind

theorem Slope.sub (hf : Slope a b f f') (hg : Slope a b g g') (hab : a ≤ b) : Slope a b (fun u => f u - g u) fun u => f' u - g' u :=
  (hf.add (hg.smul (-1) hab)).congr (fun u _ _ => by grind) fun u _ _ => by grind

/-- a number that is at most `c / n` for every `n` is not positive -/
theorem small_nonpos {x c : Rat} (h : ∀ n : Nat, 0 < n → x * n ≤ c) : x ≤ 0 := by
  rcases Rat.le_total (a := x) (b := 0) with hx | hx
  · exact hx
  · rcases Rat.le_iff_lt_or_eq.1 hx with h0 | h0
    · exfalso
      have hc : 0 ≤ c := by have := h 1 (by omega); have : ((1 : Nat) : Rat) = 1 := rfl; grind
      -- n = ⌈c / x⌉ + 1
      have hq : 0 ≤ c / x := by rw [Rat.div_def]; exact Rat.mul_nonneg hc (Rat.le_of_lt (Rat.inv_pos.2 h0))
      have h1 := Rat.lt_floor (x := c / x)
      have h2 : 0 ≤ (c / x).floor := Rat.le_floor_iff.2 (by simpa using hq)
      have h3 := h ((c / x).floor.toNat + 2) (by omega)
      have h4 : (((c / x).floor.toNat + 2 : Nat) : Rat) = ((c / x).floor : Rat) + 2 := by
        have : (((c / x).floor.toNat : Nat) : Int) = (c / x).floor := Int.toNat_of_nonneg h2
        rw [← this]; push_cast; rfl
      rw [h4] at h3
      have h5 : x * (c / x) = c := by rw [Rat.div_def, Rat.mul_comm c, ← Rat.mul_assoc, Rat.mul_inv_cancel _ (by grind), Rat.one_mul]
      have h6 := Rat.mul_le_mul_of_nonneg_left (show c / x + 1 ≤ ((c / x).floor : Rat) + 2 by grind) hx
      grind
    · rw [← h0]; exact Rat.le_refl

/-- **What is never steeper than `L` doesn't rise by more than `L` times the distance** -/
theorem Slope.rise {L : Rat} (hf : Slope a b f f') (hL : ∀ u, a ≤ u → u ≤ b → f' u ≤ L) (hab : a ≤ b) : f b - f a ≤ L * (b - a) := by
  obtain ⟨K, k0, _, k2⟩ := hf
  suffices h : f b - f a - L * (b - a) ≤ 0 by grind
  refine small_nonpos (c := K * ((b - a) * (b - a))) fun n hn => ?_
  have hn' : (0 : Rat) < n := by exact_mod_cast hn
  have hinv : (0 : Rat) < (n : Rat)⁻¹ := Rat.inv_pos.2 hn'
  have hni : (n : Rat) * (n : Rat)⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
  let d := (b - a) * (n : Rat)⁻¹
  have hd : 0 ≤ d := Rat.mul_nonneg (by grind) (Rat.le_of_lt hinv)
  have hdn : d * n = b - a := by grind
  have step : ∀ k : Nat, k ≤ n → f (a + k * d) - f a ≤ k * (L * d + K * (d * d)) := by
    intro k
    induction k with
    | zero => intro _; rw [show a + ((0 : Nat) : Rat) * d = a by rw [show ((0 : Nat) : Rat) = 0 from rfl]; grind, show ((0 : Nat) : Rat) = 0 from rfl]; grind
    | succ k ih =>
      intro hk
      have ih := ih (by omega)
      have hk0 : (0 : Rat) ≤ k := by exact_mod_cast Nat.zero_le k
      have hk1 : ((k : Rat) + 1) ≤ n := by exact_mod_cast hk
      have p0 := Rat.mul_nonneg hk0 hd
      have p1 := Rat.mul_le_mul_of_nonneg_right hk1 hd
      have e : ((k + 1 : Nat) : Rat) = k + 1 := by push_cast; rfl
      rw [e]
      have q := k2 (a + k * d) (a + (k + 1) * d) (by grind) (by grind) (by grind) (by grind)
      have q' := hL (a + k * d) (by grind) (by grind)
      have r := le_ab (f (a + (k + 1) * d) - f (a + k * d) - f' (a + k * d) * (a + (k + 1) * d - (a + k * d)))
      have s := Rat.mul_le_mul_of_nonneg_right q' hd
      rw [show a + ((k : Rat) + 1) * d - (a + k * d) = d by grind] at q r
      grind
  have last := step n (Nat.le_refl n)
  rw [show a + (n : Rat) * d = b by grind] at last
  have := Rat.mul_le_mul_of_nonneg_right last (Rat.le_of_lt hn')
  have e1 : (n : Rat) * (L * d + K * (d * d)) * n = L * (b - a) * n + K * ((b - a) * (b - a)) := by
    rw [← hdn]; grind
  grind

/-- the same for both directions -/
theorem Slope.change {L : Rat} (hf : Slope a b f f') (hL : ∀ u, a ≤ u → u ≤ b → ab (f' u) ≤ L) (hab : a ≤ b) : ab (f b - f a) ≤ L * (b - a) := by
  have h1 := hf.rise (fun u h1 h2 => (ab_le.1 (hL u h1 h2)).2) hab
  have h2 := (hf.smul (-1) hab).rise (L := L) (fun u h1 h2 => by have := (ab_le.1 (hL u h1 h2)).1; grind) hab
  rw [ab_le]; grind

theorem Slope.part (hf : Slope a b f f') {c d : Rat} (h1 : a ≤ c) (h2 : d ≤ b) : Slope c d f f' := by
  obtain ⟨K, k0, k1, k2⟩ := hf
  exact ⟨K, k0, fun u h3 h4 => k1 u (by grind) (by grind), fun u v h3 h4 h5 h6 => k2 u v (by grind) (by grind) (by grind) (by grind)⟩

end MeasureProof
