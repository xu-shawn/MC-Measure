import MeasureProof.Round

/-! # What a processor gets is possible

`one` has the operations of IEEE 754, and `all` everything that the proofs count with. `one_all` says that the first is part of the second, so all that is
proven for `all` is also true for the numbers that the C code has. -/

namespace MeasureProof

/-- a number is rounded to a whole number of `2^e` -/
def onto (e : Nat) (y : Rat) : Rat := nearest (y / pow e) * pow e

theorem onto_near (e : Nat) (y : Rat) : ab (onto e y - y) ≤ pow e / 2 := by
  have n := nearest_near (y / pow e)
  have E := pow_pos e
  have a := Rat.mul_le_mul_of_nonneg_right n.1 (Rat.le_of_lt E); have b := Rat.mul_le_mul_of_nonneg_right n.2 (Rat.le_of_lt E)
  rw [show ∀ a b c : Rat, (a - b) * c = a * c - b * c from fun a b c => by grind, div_mul] at a; rw [Rat.add_mul, div_mul] at b
  unfold onto; rw [ab_le]; constructor <;> grind

theorem nearest_le {z : Rat} {n : Int} (h : z ≤ n) : nearest z ≤ n := by
  have := (nearest_near z).2
  have h1 : (nearest z : Rat) < ((n + 1 : Int) : Rat) := by push_cast; grind
  have : nearest z < n + 1 := by exact_mod_cast h1
  omega
theorem nearest_ge {z : Rat} {n : Int} (h : (n : Rat) ≤ z) : n ≤ nearest z := by
  have := (nearest_near z).1
  have h1 : ((n - 1 : Int) : Rat) < (nearest z : Rat) := by push_cast; grind
  have : n - 1 < nearest z := by exact_mod_cast h1
  omega

/-- it doesn't cross 0 or a whole number of `2^e` -/
theorem onto_keeps {e E : Nat} (he : e ≤ E) {y : Rat} : (0 ≤ y → 0 ≤ onto e y) ∧ (y ≤ pow E → onto e y ≤ pow E) := by
  have P := pow_pos e
  constructor
  · intro h
    have a : (0 : Int) ≤ nearest (y / pow e) := nearest_ge (Rat.le_of_mul_le_mul_right (by rw [div_mul]; simpa using h) P)
    have a' : (0 : Rat) ≤ nearest (y / pow e) := by exact_mod_cast a
    exact Rat.mul_nonneg a' (Rat.le_of_lt P)
  · intro h
    have e1 : pow E = ((2 ^ (E - e) : Nat) : Int) * pow e := by
      rw [show E = E - e + e by omega, pow_add, Nat.add_sub_cancel]; rfl
    have a : nearest (y / pow e) ≤ ((2 ^ (E - e) : Nat) : Int) := nearest_le (Rat.le_of_mul_le_mul_right (by rw [div_mul, ← e1]; exact h) P)
    have a' : (nearest (y / pow e) : Rat) ≤ (((2 ^ (E - e) : Nat) : Int) : Rat) := by exact_mod_cast a
    rw [e1]; exact Rat.mul_le_mul_of_nonneg_right a' (Rat.le_of_lt P)

/-- the power of 2 that is taken for a number, with `b` bits after the first one -/
theorem log_spec (b : Nat) (y : Rat) : ((size y).floor.toNat.log2 - b = 0) ∨ (0 < (size y).floor.toNat.log2 - b ∧ pow ((size y).floor.toNat.log2 - b + b) ≤ size y) := by
  rcases Nat.eq_zero_or_pos ((size y).floor.toNat.log2 - b) with h | h
  · exact Or.inl h
  · refine Or.inr ⟨h, ?_⟩
    have ne : (size y).floor.toNat ≠ 0 := by intro h0; rw [h0] at h; simp at h
    have a := Nat.log2_self_le ne
    rw [show (size y).floor.toNat.log2 - b + b = (size y).floor.toNat.log2 by omega]
    have f := Rat.floor_le (size y)
    have b1 : pow (size y).floor.toNat.log2 ≤ ((size y).floor.toNat : Nat) := by unfold pow; exact_mod_cast a
    have b2 : (((size y).floor.toNat : Nat) : Rat) = ((size y).floor : Rat) := by
      have : ((size y).floor.toNat : Int) = (size y).floor := Int.toNat_of_nonneg (by omega)
      exact_mod_cast congrArg (fun i : Int => (i : Rat)) this
    grind

theorem toDouble_eq (x : Rat) : toDouble x * pow 1100 = onto ((size (x * pow 1100)).floor.toNat.log2 - 52) (x * pow 1100) := by
  unfold toDouble onto; rw [div_mul]
theorem toSingle_eq (x : Rat) : toSingle x * pow 149 = onto ((size (x * pow 149)).floor.toNat.log2 - 23) (x * pow 149) := by
  unfold toSingle onto expo; rw [div_mul]

/-- rounding with a number of bits, for numbers that are a multiple of `2^-E` -/
theorem keeps_of {x r : Rat} {b E : Nat} (h : r * pow E = onto ((size (x * pow E)).floor.toNat.log2 - b) (x * pow E)) : KeepsEnds x r := by
  have P := pow_pos E
  constructor
  · intro h0
    have := (onto_keeps (e := (size (x * pow E)).floor.toNat.log2 - b) (E := _) (Nat.le_refl _) (y := x * pow E)).1 (Rat.mul_nonneg h0 (Rat.le_of_lt P))
    rw [← h] at this
    exact Rat.le_of_mul_le_mul_right (by rw [Rat.zero_mul]; exact this) P
  · intro h1
    refine Rat.le_of_mul_le_mul_right (c := pow E) ?_ P
    rw [h, Rat.one_mul]
    have y1 : x * pow E ≤ pow E := by have := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt P); rwa [Rat.one_mul] at this
    rcases Rat.le_total (a := x * pow E) (b := 0) with h2 | h2
    · -- not over 0
      have Q := pow_pos ((size (x * pow E)).floor.toNat.log2 - b)
      have a : nearest (x * pow E / pow ((size (x * pow E)).floor.toNat.log2 - b)) ≤ 0 := nearest_le (Rat.le_of_mul_le_mul_right (by rw [div_mul]; simpa using h2) Q)
      have a' : (nearest (x * pow E / pow ((size (x * pow E)).floor.toNat.log2 - b)) : Rat) ≤ 0 := by exact_mod_cast a
      have := Rat.mul_le_mul_of_nonneg_right a' (Rat.le_of_lt Q)
      unfold onto; grind
    · have s : size (x * pow E) = x * pow E := by unfold size; rw [ite_eq_left h2]
      refine (onto_keeps ?_).2 y1
      rcases log_spec b (x * pow E) with h3 | h3
      · omega
      · have := pow_le (Rat.le_trans h3.2 (by rw [s]; exact y1)); omega

/-- **The doubles of IEEE 754 are near enough** -/
theorem near_double (x : Rat) : Rounds2 x (toDouble x) := by
  have P := pow_pos 1100
  have n := onto_near ((size (x * pow 1100)).floor.toNat.log2 - 52) (x * pow 1100)
  rw [← toDouble_eq] at n
  have e : ab (toDouble x * pow 1100 - x * pow 1100) = ab (toDouble x - x) * pow 1100 := by
    rw [show toDouble x * pow 1100 - x * pow 1100 = pow 1100 * (toDouble x - x) by grind, ab_mul_nonneg (Rat.le_of_lt P)]; grind
  rw [e] at n
  have s : size (x * pow 1100) = ab x * pow 1100 := by
    rw [size_ab, show x * pow 1100 = pow 1100 * x by grind, ab_mul_nonneg (Rat.le_of_lt P)]; grind
  unfold Rounds2
  have x0 := ab_nonneg x
  refine Rat.le_of_mul_le_mul_right (c := pow 1100) (Rat.le_trans n ?_) P
  rcases log_spec 52 (x * pow 1100) with h | h
  · rw [h]
    have a : pow 0 / 2 ≤ 1 / 9007199254740992 * pow 1100 := by decide +kernel
    have b := Rat.mul_nonneg x0 (Rat.le_of_lt P)
    grind
  · have h2 := h.2
    rw [pow_add, s, show pow 52 = 4503599627370496 by decide +kernel] at h2
    grind

/-- the float of a number is a float -/
theorem single_float (x : Rat) : IsSingle (toSingle x) := by
  have h := toSingle_eq x
  refine ⟨nearest (x * pow 149 / pow ((size (x * pow 149)).floor.toNat.log2 - 23)), (size (x * pow 149)).floor.toNat.log2 - 23, ?_, ?_, by rw [h, ← int_pow]; rfl⟩
  all_goals
    have P := pow_pos ((size (x * pow 149)).floor.toNat.log2 - 23)
    have top : size (x * pow 149) ≤ pow 24 * pow ((size (x * pow 149)).floor.toNat.log2 - 23) := by
      rw [← pow_add]
      have a : (size (x * pow 149)).floor.toNat < 2 ^ ((size (x * pow 149)).floor.toNat.log2 + 1) := Nat.lt_log2_self
      have b : (size (x * pow 149)) < ((size (x * pow 149)).floor : Rat) + 1 := by have := Rat.lt_floor (x := size (x * pow 149)); grind
      have s0 := size_nonneg (x * pow 149)
      have f0 : (0 : Int) ≤ (size (x * pow 149)).floor := Rat.le_floor_iff.2 (by simpa using s0)
      have c : (((size (x * pow 149)).floor.toNat + 1 : Nat) : Rat) ≤ pow ((size (x * pow 149)).floor.toNat.log2 + 1) := by unfold pow; exact_mod_cast a
      have d : (((size (x * pow 149)).floor.toNat : Nat) : Rat) = ((size (x * pow 149)).floor : Rat) := by
        have : ((size (x * pow 149)).floor.toNat : Int) = (size (x * pow 149)).floor := Int.toNat_of_nonneg f0
        exact_mod_cast congrArg (fun i : Int => (i : Rat)) this
      have e := le_pow (show (size (x * pow 149)).floor.toNat.log2 + 1 ≤ 24 + ((size (x * pow 149)).floor.toNat.log2 - 23) by omega)
      push_cast at c; grind
    have t : -(pow 24 * pow ((size (x * pow 149)).floor.toNat.log2 - 23)) ≤ x * pow 149 ∧ x * pow 149 ≤ pow 24 * pow ((size (x * pow 149)).floor.toNat.log2 - 23) := by
      rw [← ab_le, ← size_ab]; exact top
    have e24 : pow 24 = ((16777216 : Int) : Rat) := by decide +kernel
  · exact nearest_ge (Rat.le_of_mul_le_mul_right (by rw [div_mul]; rw [e24] at t; push_cast at t ⊢; grind) P)
  · exact nearest_le (Rat.le_of_mul_le_mul_right (by rw [div_mul]; rw [e24] at t; exact t.2) P)

theorem single_same {x : Rat} (h : IsSingle x) : toSingle x = x := by
  obtain ⟨m, k, h1, h2, h3⟩ := h
  rw [← int_pow] at h3
  rcases expo_spec (x * pow 149) with h | h
  · exact toSingle_exact (split_pow h3 (by omega))
  · rcases Nat.lt_or_ge k (expo (x * pow 149)) with h4 | h4
    · -- it is 2^24 or its negative, times a power of 2
      have s : size (x * pow 149) ≤ pow (24 + k) := by
        have m1 : (m : Rat) ≤ ((16777216 : Int) : Rat) := Rat.intCast_le_intCast.2 h2
        have m2 : ((-16777216 : Int) : Rat) ≤ m := Rat.intCast_le_intCast.2 h1
        rw [show ((16777216 : Int) : Rat) = 16777216 from rfl] at m1; rw [show ((-16777216 : Int) : Rat) = -16777216 from rfl] at m2
        have K := pow_pos k
        have e24 : pow 24 = 16777216 := by decide +kernel
        rw [size_ab, h3, pow_add, e24, ab_le]
        have := Rat.mul_le_mul_of_nonneg_right m1 (Rat.le_of_lt K); have := Rat.mul_le_mul_of_nonneg_right m2 (Rat.le_of_lt K)
        constructor <;> grind
      have h5 := pow_le (Rat.le_trans h.2 s)
      have h6 : expo (x * pow 149) = k + 1 := by omega
      have h7 : size (x * pow 149) = pow (24 + k) := by have := h.2; rw [h6, show k + 1 + 23 = 24 + k by omega] at this; grind
      have : ∃ n : Int, x * pow 149 = n * pow (24 + k) := by
        unfold size at h7; split at h7
        · exact ⟨1, by rw [h7]; grind⟩
        · exact ⟨-1, by push_cast; grind⟩
      obtain ⟨n, hn⟩ := this
      exact toSingle_exact (split_pow hn (by omega))
    · exact toSingle_exact (split_pow h3 h4)

/-- a float from 0 on without the whole number before it is a float again -/
theorem single_frac {x : Rat} (h : IsSingle x) (h0 : 0 ≤ x) : IsSingle (x - x.floor) := by
  obtain ⟨m, k, h1, h2, h3⟩ := h
  have P := pow_pos 149
  have f1 := Rat.floor_le x
  have f2 := Rat.lt_floor (x := x)
  have f0 : (0 : Int) ≤ x.floor := Rat.le_floor_iff.2 h0
  rcases Nat.lt_or_ge k 149 with hk | hk
  · -- both are multiples of 2^k
    have e : pow 149 = ((2 ^ (149 - k) : Nat) : Int) * pow k := by rw [show 149 = 149 - k + k by omega, pow_add, Nat.add_sub_cancel]; rfl
    have K := pow_pos k
    have d : (x - x.floor) * pow 149 = ((m - x.floor * (2 ^ (149 - k) : Nat) : Int) : Rat) * pow k := by
      rw [← int_pow] at h3
      rw [show (x - x.floor) * pow 149 = x * pow 149 - x.floor * pow 149 by grind, h3, e]; push_cast; grind
    refine ⟨m - x.floor * (2 ^ (149 - k) : Nat), k, ?_, ?_, by rw [d, int_pow]⟩
    · have a : (0 : Rat) ≤ ((m - x.floor * (2 ^ (149 - k) : Nat) : Int) : Rat) := by
        refine Rat.le_of_mul_le_mul_right (c := pow k) ?_ K
        rw [← d, Rat.zero_mul]; exact Rat.mul_nonneg (by grind) (Rat.le_of_lt P)
      have : (0 : Int) ≤ m - x.floor * (2 ^ (149 - k) : Nat) := by exact_mod_cast a
      omega
    · have := Int.mul_nonneg f0 (Int.natCast_nonneg (2 ^ (149 - k))); omega
  · -- it is a whole number itself
    have e : x = ((m * (2 ^ (k - 149) : Nat) : Int) : Rat) := by
      rw [← int_pow, split_pow (n := m) rfl hk] at h3
      exact Rat.le_antisymm (scale (by rw [h3]; exact Rat.le_refl)) (scale (by rw [h3]; exact Rat.le_refl))
    have z : x - x.floor = 0 := by rw [e, Rat.floor_intCast]; grind
    rw [z]; exact ⟨0, 0, by decide, by decide, by decide +kernel⟩

theorem single_twice {x : Rat} (h : IsSingle x) (k : Nat) : IsSingle ((2 ^ k : Nat) * x) := by
  obtain ⟨m, j, h1, h2, h3⟩ := h
  exact ⟨m, k + j, h1, h2, by rw [Rat.mul_assoc, h3, Nat.pow_add]; push_cast; grind⟩

/-- **`one` rounds like a processor does**: the sums, `twice` and `frac` are the rounded results too, for numbers that are floats, or doubles -/
theorem one_ieee :
    (∀ a b, IsSingle a → IsSingle b → one.add a b = toSingle (a + b)) ∧ (∀ a b, toDouble b = b → one.add2 a b = toDouble (a + b)) ∧
    (∀ k a, IsSingle a → one.twice k a = toSingle ((2 ^ k : Nat) * a)) ∧ (∀ a, IsSingle a → 0 ≤ a → one.frac a a.floor = toSingle (a - a.floor)) := by
  refine ⟨fun a b ha hb => ?_, fun a b hb => ?_, fun k a ha => (single_same (single_twice ha k)).symm, fun a ha h0 => (single_same (single_frac ha h0)).symm⟩
  · show (if a = 0 then b else if b = 0 then a else toSingle (a + b)) = _
    split
    · rename_i h; subst h; rw [Rat.zero_add, single_same hb]
    · split
      · rename_i h; subst h; rw [Rat.add_zero, single_same ha]
      · rfl
  · show (if a = 0 then b else toDouble (a + b)) = _
    split
    · rename_i h; subst h; rw [Rat.zero_add, hb]
    · rfl

/-! ## Every operation gives something that is possible -/

theorem add_one (a b : Rat) : all.add a b (one.add a b) := by
  show Sum a b (if a = 0 then b else if b = 0 then a else toSingle (a + b))
  have same : ∀ x : Rat, Rounds x x := fun x k _ _ => by
    rw [show x - x = 0 by grind, ab_zero]
    have : (0 : Rat) ≤ (2 ^ k : Nat) := by exact_mod_cast Nat.zero_le _
    grind
  split
  · rename_i h; subst h; exact ⟨by rw [Rat.zero_add]; exact same b, fun _ => rfl, fun h => h⟩
  · split
    · rename_i h; subst h; exact ⟨by rw [Rat.add_zero]; exact same a, fun h => h, fun _ => rfl⟩
    · exact ⟨near_single _, fun h => absurd h (by assumption), fun h => absurd h (by assumption)⟩
theorem add2_one (a b : Rat) : all.add2 a b (one.add2 a b) := by
  show Rounds2 (a + b) (if a = 0 then b else toDouble (a + b)) ∧ (a = 0 → (if a = 0 then b else toDouble (a + b)) = b)
  split
  · rename_i h; subst h
    refine ⟨?_, fun _ => rfl⟩
    have := ab_nonneg b
    unfold Rounds2; rw [show b - (0 + b) = 0 by grind, ab_zero, Rat.zero_add]; grind
  · exact ⟨near_double _, fun h => absurd h (by assumption)⟩
theorem sub_one (a b : Rat) : all.sub a b (one.sub a b) := near_single _
theorem mul_one (a b : Rat) : all.mul a b (one.mul a b) := Or.inr (near_single _)
theorem div_one (a b : Rat) : all.div a b (one.div a b) := near_single _
theorem float_one (a : Rat) : all.float a (one.float a) := ⟨near_single _, keeps_of (toSingle_eq _)⟩
theorem sub2_one (a b : Rat) : all.sub2 a b (one.sub2 a b) := near_double _
theorem mul2_one (a b : Rat) : all.mul2 a b (one.mul2 a b) := ⟨near_double _, fun h => by subst h; show toDouble (0 * b) = 0; rw [Rat.zero_mul]; decide +kernel⟩
theorem twice_one (k : Nat) (a : Rat) : all.twice k a (one.twice k a) := rfl
theorem frac_one (a b : Rat) : all.frac a b (one.frac a b) := rfl
theorem frac2_one (a b : Rat) : all.frac2 a b (one.frac2 a b) := ⟨near_double _, keeps_of (toDouble_eq _)⟩

/-- **What a processor gets is possible** -/
theorem one_all :
    (∀ a b, all.add a b (one.add a b)) ∧ (∀ a b, all.sub a b (one.sub a b)) ∧ (∀ a b, all.mul a b (one.mul a b)) ∧ (∀ a b, all.div a b (one.div a b)) ∧
    (∀ a, all.float a (one.float a)) ∧ (∀ a b, all.add2 a b (one.add2 a b)) ∧ (∀ a b, all.sub2 a b (one.sub2 a b)) ∧ (∀ a b, all.mul2 a b (one.mul2 a b)) ∧
    (∀ k a, all.twice k a (one.twice k a)) ∧ (∀ a b, all.frac a b (one.frac a b)) ∧ (∀ a b, all.frac2 a b (one.frac2 a b)) :=
  ⟨add_one, sub_one, mul_one, div_one, float_one, add2_one, sub2_one, mul2_one, twice_one, frac_one, frac2_one⟩

end MeasureProof
