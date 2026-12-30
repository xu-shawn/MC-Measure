import MeasureProof.Floats

/-! # The floats of IEEE 754

Every number in single precision is a whole number with up to 24 bits times a power of 2, and at least 2^-149. A result is
rounded to the nearest one, and to the even one of two that are equally near. Everything is multiplied by 2^149 here, then
these are whole numbers. -/

namespace MeasureProof

/-- the nearest whole number -/
def nearest (z : Rat) : Int :=
  if z - z.floor < 1 / 2 then z.floor else if 1 / 2 < z - z.floor then z.floor + 1 else if z.floor % 2 = 0 then z.floor else z.floor + 1

/-- 2^k as a fraction -/
def pow (k : Nat) : Rat := (2 ^ k : Nat)

def size (y : Rat) : Rat := if 0 ≤ y then y else -y

/-- the floats around `y / 2^149` are `2^expo / 2^149` apart -/
def expo (y : Rat) : Nat := (size y).floor.toNat.log2 - 23

def toSingle (x : Rat) : Rat := nearest (x * pow 149 / pow (expo (x * pow 149))) * pow (expo (x * pow 149)) / pow 149

def IsSingle (v : Rat) : Prop := ∃ (m : Int) (k : Nat), -16777216 ≤ m ∧ m ≤ 16777216 ∧ v * pow 149 = (m * (2 ^ k : Nat) : Int)

/-- the float after a whole number under 0 -/
def nextSingle (x : Int) : Rat := (x * pow 149 + pow ((2 * x.natAbs - 1).log2 + 125)) / pow 149

theorem pow_pos (k : Nat) : 0 < pow k := by
  unfold pow; have := Nat.two_pow_pos k; exact_mod_cast this

theorem pow_add (a b : Nat) : pow (a + b) = pow a * pow b := by unfold pow; rw [Nat.pow_add]; push_cast; rfl

theorem pow_zero : pow 0 = 1 := rfl

theorem div_mul (a : Rat) (k : Nat) : a / pow k * pow k = a := by
  have := pow_pos k
  exact Rat.div_mul_cancel (by grind)

theorem mul_div (a : Rat) (k : Nat) : a * pow k / pow k = a := by
  have := pow_pos k
  rw [Rat.div_def, Rat.mul_assoc, Rat.mul_inv_cancel _ (by grind), Rat.mul_one]

theorem nearest_int (n : Int) : nearest n = n := by
  unfold nearest; rw [Rat.floor_intCast, ite_eq_left (by grind)]

/-! ## Rounding without large numbers

`toSingle` is easy to reason about, but slow, and doubles are even slower like that. `quickly` gives the same numbers (`quickly_eq`), and the compiled
code of `toSingle` and `toDouble` uses it. -/

/-- rounding to `b` more bits than the first one, or to a multiple of 2^-E: `toSingle` for 23 and 149, and `toDouble` for 52 and 1100 -/
def slowly (b E : Nat) (x : Rat) : Rat := let y := x * pow E; let e := (size y).floor.toNat.log2 - b; nearest (y / pow e) * pow e / pow E
/-- the same, where the denominator is a power of 2 -/
def quickly (b E : Nat) (x : Rat) : Rat :=
  let k := x.den.log2
  if x.den = 2 ^ k ∧ k ≤ E then
    let d := x.num.natAbs.log2 - b
    if d = 0 then x else mkRat (nearest (mkRat x.num (2 ^ d)) * (2 ^ d : Nat)) (2 ^ k)
  else slowly b E x

theorem log2_shift {n : Nat} (hn : n ≠ 0) (j : Nat) : (n * 2 ^ j).log2 = n.log2 + j := by
  have h : n * 2 ^ j ≠ 0 := Nat.mul_ne_zero hn (by have := Nat.two_pow_pos j; omega)
  rw [Nat.log2_eq_iff h]
  have a := Nat.log2_self_le hn
  have b := Nat.lt_log2_self (n := n)
  rw [Nat.pow_add, show n.log2 + j + 1 = n.log2 + 1 + j by omega, Nat.pow_add]
  exact ⟨Nat.mul_le_mul_right _ a, Nat.mul_lt_mul_of_pos_right b (Nat.two_pow_pos j)⟩

theorem size_int (n : Int) (j : Nat) : (size (n * pow j)).floor.toNat = n.natAbs * 2 ^ j := by
  have J := pow_pos j
  have e : size ((n : Rat) * pow j) = ((n.natAbs * 2 ^ j : Nat) : Int) := by
    rw [Rat.intCast_natCast, Rat.natCast_mul, ← Rat.intCast_natCast n.natAbs, show ((2 ^ j : Nat) : Rat) = pow j from rfl]
    unfold size
    rcases Int.le_total 0 n with h | h
    · have h1 : (0 : Rat) ≤ n := by exact_mod_cast h
      rw [ite_eq_left (Rat.mul_nonneg h1 (Rat.le_of_lt J)), show ((n.natAbs : Nat) : Int) = n by omega]
    · have h1 : (0 : Rat) ≤ -(n : Rat) := by have : (n : Rat) ≤ 0 := by exact_mod_cast h
                                             grind
      have h2 := Rat.mul_nonneg h1 (Rat.le_of_lt J)
      rw [show ((n.natAbs : Nat) : Int) = -n by omega, Rat.intCast_neg]
      split <;> grind
  rw [e, Rat.floor_intCast]; omega

theorem quickly_eq (b E : Nat) (x : Rat) : slowly b E x = quickly b E x := by
  unfold quickly
  dsimp only
  split
  · rename_i h
    obtain ⟨hk, hE⟩ := h
    have hx : x = x.num / pow x.den.log2 := by
      have := Rat.mkRat_self x; rw [Rat.mkRat_eq_div] at this
      unfold pow; rw [← hk]; exact this.symm
    generalize hK : x.den.log2 = k at *
    generalize x.num = n at *
    have E1 := pow_pos E
    have e0 : pow E = pow k * pow (E - k) := by rw [← pow_add]; congr 1; omega
    have hy : x * pow E = n * pow (E - k) := by rw [hx, e0, ← Rat.mul_assoc, div_mul]
    unfold slowly
    dsimp only
    rw [hy, size_int]
    have whole : ∀ e, e ≤ E - k → (nearest (n * pow (E - k) / pow e) : Rat) * pow e / pow E = x := by
      intro e he
      have : (n : Rat) * pow (E - k) / pow e = ((n * (2 ^ (E - k - e) : Nat) : Int) : Rat) := by
        rw [show pow (E - k) = pow (E - k - e) * pow e by rw [← pow_add]; congr 1; omega, ← Rat.mul_assoc, mul_div]; unfold pow; push_cast; rfl
      rw [this, nearest_int, ← this, div_mul, ← hy, mul_div]
    rcases Nat.eq_zero_or_pos n.natAbs with h0 | h0
    · rw [h0, Nat.zero_mul, show Nat.log2 0 = 0 from rfl, Nat.zero_sub, ite_eq_left rfl]
      exact whole 0 (Nat.zero_le _)
    · rw [log2_shift (by omega)]
      split
      · exact whole _ (by omega)
      · generalize hd : n.natAbs.log2 - b = d at *
        rw [show n.natAbs.log2 + (E - k) - b = d + (E - k) by omega, pow_add, Rat.mkRat_eq_div, Rat.mkRat_eq_div]
        have q : (n : Rat) * pow (E - k) / (pow d * pow (E - k)) = n / ((2 ^ d : Nat) : Rat) := by
          have := pow_pos (E - k); have := pow_pos d
          show _ = (n : Rat) / pow d
          rw [show (n : Rat) * pow (E - k) = (n / pow d) * (pow d * pow (E - k)) by rw [← Rat.mul_assoc, div_mul]]
          exact Rat.mul_div_cancel (by have := Rat.mul_pos ‹0 < pow d› ‹0 < pow (E - k)›; grind)
        rw [q]
        have z : ∀ v : Rat, v * (pow d * pow (E - k)) / pow E = v * pow d / pow k := by
          intro v
          have := pow_pos (E - k); have := pow_pos k
          rw [e0, show v * (pow d * pow (E - k)) = v * pow d / pow k * (pow k * pow (E - k)) by rw [← Rat.mul_assoc, ← Rat.mul_assoc, div_mul]]
          exact Rat.mul_div_cancel (by have := Rat.mul_pos ‹0 < pow k› ‹0 < pow (E - k)›; grind)
        rw [z]; unfold pow; push_cast; rfl
  · rfl

def quickSingle (x : Rat) : Rat := quickly 23 149 x
@[csimp] theorem toSingle_quick : @toSingle = @quickSingle := funext fun x => quickly_eq 23 149 x

/-! ## How near they are -/

theorem nearest_near (z : Rat) : z - 1 / 2 ≤ nearest z ∧ nearest z ≤ z + 1 / 2 := by
  have h1 := Rat.floor_le z
  have h2 := Rat.lt_floor_add_one z
  have e : ((z.floor + 1 : Int) : Rat) = z.floor + 1 := by push_cast; rfl
  rw [e] at h2
  unfold nearest
  repeat' split
  all_goals (try rw [e])
  all_goals constructor <;> grind

theorem size_nonneg (y : Rat) : 0 ≤ size y := by unfold size; split <;> grind

/-- how large a number with this exponent is -/
theorem expo_spec (y : Rat) : (expo y = 0 ∧ size y < pow 24) ∨ (0 < expo y ∧ pow (expo y + 23) ≤ size y) := by
  have h0 := size_nonneg y
  have h1 := Rat.floor_le (size y)
  have h2 := Rat.lt_floor_add_one (size y)
  have h3 : 0 ≤ (size y).floor := Rat.le_floor_iff.2 h0
  unfold expo
  generalize size y = s at *
  obtain ⟨n, hn⟩ : ∃ n : Nat, s.floor = n := ⟨s.floor.toNat, by omega⟩
  rw [hn] at h1 h2 ⊢
  rw [show ((n : Int)).toNat = n from rfl]
  have h1 : (n : Rat) ≤ s := h1
  have h2 : s < ((n + 1 : Nat) : Rat) := h2
  by_cases h : n.log2 ≤ 23
  · left
    refine ⟨by omega, ?_⟩
    have : n + 1 ≤ 2 ^ 24 := by
      have h4 := Nat.lt_log2_self (n := n)
      have := Nat.pow_le_pow_right (n := 2) (by omega) (show n.log2 + 1 ≤ 24 by omega)
      omega
    have : ((n + 1 : Nat) : Rat) ≤ pow 24 := by unfold pow; exact_mod_cast this
    grind
  · right
    refine ⟨by omega, ?_⟩
    rw [Nat.sub_add_cancel (by omega)]
    have : 2 ^ n.log2 ≤ n := Nat.log2_self_le (by intro h0; subst h0; simp at h)
    have : pow n.log2 ≤ (n : Rat) := by unfold pow; exact_mod_cast this
    grind

/-- a multiple of the spacing stays what it is -/
theorem toSingle_exact {x : Rat} {n : Int} (h : x * pow 149 = n * pow (expo (x * pow 149))) : toSingle x = x := by
  unfold toSingle
  generalize expo (x * pow 149) = k at *
  rw [h, mul_div, nearest_int, ← h, mul_div]

/-- a multiple of a smaller power of 2 is one of a larger one -/
theorem split_pow {y : Rat} {n : Int} {j k : Nat} (h : y = n * pow j) (hk : k ≤ j) : y = ((n * (2 ^ (j - k) : Nat) : Int) : Rat) * pow k := by
  rw [h, show pow j = pow (j - k) * pow k by rw [← pow_add, Nat.sub_add_cancel hk]]
  unfold pow; push_cast; grind

theorem on_scaled {x : Rat} {k : Nat} (h : On k x) (hk : k ≤ 149) : ∃ n : Int, x * pow 149 = n * pow (149 - k) := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, ?_⟩
  rw [← hn, show pow 149 = pow k * pow (149 - k) by rw [← pow_add, Nat.add_sub_cancel' hk], ← Rat.mul_assoc]; rfl

theorem toSingle_near {x : Rat} (h : On 100 x) : toSingle x * pow 149 ≤ x * pow 149 + size (x * pow 149) / 16777216 ∧
    x * pow 149 - size (x * pow 149) / 16777216 ≤ toSingle x * pow 149 := by
  have hs := size_nonneg (x * pow 149)
  rcases expo_spec (x * pow 149) with ⟨h1, _⟩ | ⟨h1, h2⟩
  · obtain ⟨n, hn⟩ := on_scaled h (by omega)
    rw [toSingle_exact (split_pow hn (by omega))]
    constructor <;> grind
  · have hn := nearest_near (x * pow 149 / pow (expo (x * pow 149)))
    unfold toSingle
    rw [div_mul]
    rw [pow_add, show pow 23 = 8388608 by decide +kernel] at h2
    have hp := pow_pos (expo (x * pow 149))
    have hd := div_mul (x * pow 149) (expo (x * pow 149))
    generalize pow (expo (x * pow 149)) = p at *
    generalize x * pow 149 / p = z at *
    have m1 := Rat.mul_le_mul_of_nonneg_right hn.1 (Rat.le_of_lt hp)
    have m2 := Rat.mul_le_mul_of_nonneg_right hn.2 (Rat.le_of_lt hp)
    constructor <;> grind

theorem scale {a b : Rat} (h : a * pow 149 ≤ b * pow 149) : a ≤ b := Rat.le_of_mul_le_mul_right h (pow_pos 149)

theorem whole_single {n : Int} (h1 : -16777216 ≤ n) (h2 : n ≤ 16777216) : toSingle n = n := by
  have hs : size (n * pow 149) ≤ pow 24 * pow 149 := by
    have a1 : (n : Rat) ≤ pow 24 := by rw [show pow 24 = ((16777216 : Int) : Rat) by decide +kernel]; exact Rat.intCast_le_intCast.2 h2
    have a2 : -(n : Rat) ≤ pow 24 := by rw [show pow 24 = ((16777216 : Int) : Rat) by decide +kernel, show -(n : Rat) = ((-n : Int) : Rat) by push_cast; rfl]; exact Rat.intCast_le_intCast.2 (by omega)
    have hp := pow_pos 149
    unfold size; split
    · exact Rat.mul_le_mul_of_nonneg_right a1 (Rat.le_of_lt hp)
    · rw [← Rat.neg_mul]; exact Rat.mul_le_mul_of_nonneg_right a2 (Rat.le_of_lt hp)
  rcases expo_spec ((n : Rat) * pow 149) with ⟨h3, _⟩ | ⟨h3, h4⟩
  · exact toSingle_exact (split_pow rfl (by omega))
  · have h5 : pow (expo ((n : Rat) * pow 149) + 23) ≤ pow 173 := by rw [show (173 : Nat) = 24 + 149 from rfl, pow_add 24 149]; exact Rat.le_trans h4 hs
    have h6 : expo ((n : Rat) * pow 149) + 23 ≤ 173 := by
      apply Classical.byContradiction; intro h
      have h7 : (2 : Nat) ^ 173 < 2 ^ (expo ((n : Rat) * pow 149) + 23) := Nat.pow_lt_pow_right (by omega) (by omega)
      have h8 : pow 173 < pow (expo ((n : Rat) * pow 149) + 23) := by unfold pow; exact Rat.natCast_lt_natCast.2 h7
      grind
    by_cases h7 : expo ((n : Rat) * pow 149) ≤ 149
    · exact toSingle_exact (split_pow rfl h7)
    · -- only 2^24 itself is that large, and it is even
      have h8 : expo ((n : Rat) * pow 149) = 150 := by omega
      rw [h8, show 150 + 23 = 24 + 149 from rfl, pow_add] at h4
      have h9 : n = 16777216 ∨ n = -16777216 := by
        have e : pow 24 = 16777216 := by decide +kernel
        have hp := pow_pos 149
        unfold size at h4
        split at h4
        · have := Rat.le_of_mul_le_mul_right h4 hp
          rw [e] at this; left
          have : (16777216 : Int) ≤ n := Rat.intCast_le_intCast.1 this
          omega
        · rw [← Rat.neg_mul] at h4
          have := Rat.le_of_mul_le_mul_right h4 hp
          rw [e, show -(n : Rat) = ((-n : Int) : Rat) by push_cast; rfl] at this; right
          have : (16777216 : Int) ≤ -n := Rat.intCast_le_intCast.1 this
          omega
      rcases h9 with rfl | rfl
      · exact toSingle_exact (n := 8388608) (by rw [h8]; decide +kernel)
      · exact toSingle_exact (n := -8388608) (by rw [h8]; decide +kernel)

theorem keeps_single {x : Rat} (h : On 50 x) : On 50 (toSingle x) := by
  obtain ⟨n, hn⟩ := on_scaled h (by omega)
  by_cases hk : expo (x * pow 149) ≤ 99
  · rw [toSingle_exact (split_pow hn hk)]; exact h
  · refine ⟨nearest (x * pow 149 / pow (expo (x * pow 149))) * (2 ^ (expo (x * pow 149) - 99) : Nat), ?_⟩
    unfold toSingle
    have hp := pow_pos 99
    have e1 : pow (expo (x * pow 149)) = pow (expo (x * pow 149) - 99) * pow 99 := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    have e2 : pow 149 = pow 50 * pow 99 := by rw [← pow_add]
    generalize nearest (x * pow 149 / pow (expo (x * pow 149))) = m at *
    generalize expo (x * pow 149) = k at *
    rw [show (((m * (2 ^ (k - 99) : Nat) : Int)) : Rat) = m * pow (k - 99) by unfold pow; push_cast; rfl, e1]
    show m * (pow (k - 99) * pow 99) / pow 149 * pow 50 = _
    have h5 := pow_pos 50
    have h6 := pow_pos 149
    rw [e2] at h6 ⊢
    rw [← Rat.mul_assoc]
    generalize (m : Rat) * pow (k - 99) = z at *
    have := Rat.div_mul_cancel (a := z * pow 99) (b := pow 50 * pow 99) (by grind)
    have h7 : z * pow 99 / (pow 50 * pow 99) * pow 50 * pow 99 = z * pow 99 := by rw [Rat.mul_assoc]; exact this
    exact Rat.le_antisymm (Rat.le_of_mul_le_mul_right (by rw [h7]; exact Rat.le_refl) hp) (Rat.le_of_mul_le_mul_right (by rw [h7]; exact Rat.le_refl) hp)

theorem int_pow (n : Int) (k : Nat) : (n : Rat) * pow k = ((n * (2 ^ k : Nat) : Int) : Rat) := by unfold pow; push_cast; rfl

theorem next_single {x : Int} (h1 : -16777216 ≤ x) (h2 : x < 0) {v : Rat} (hv : IsSingle v) : nextSingle x ≤ v ↔ (x : Rat) < v := by
  obtain ⟨m, k, m1, m2, hm⟩ := hv
  have hp := pow_pos 149
  -- with everything times 2^149
  have goal : (nextSingle x ≤ v ↔ (x : Rat) < v) ↔ (x * (2 ^ 149 : Nat) + (2 ^ ((2 * x.natAbs - 1).log2 + 125) : Nat) ≤ m * (2 ^ k : Nat) ↔ x * (2 ^ 149 : Nat) < m * (2 ^ k : Nat)) := by
    have e1 : nextSingle x ≤ v ↔ nextSingle x * pow 149 ≤ v * pow 149 := ⟨fun h => Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hp), scale⟩
    have e2 : (x : Rat) < v ↔ (x : Rat) * pow 149 < v * pow 149 := ⟨fun h => Rat.mul_lt_mul_of_pos_right h hp, fun h => by
      apply Classical.byContradiction; intro h'
      have := Rat.mul_le_mul_of_nonneg_right (Rat.not_lt.1 h') (Rat.le_of_lt hp); grind⟩
    rw [e1, e2, hm]
    unfold nextSingle
    rw [div_mul, int_pow,
      show ∀ q, pow q = (((2 ^ q : Nat) : Int) : Rat) from fun q => rfl, ← Rat.intCast_add, Rat.intCast_le_intCast, Rat.intCast_lt_intCast]
  rw [goal]
  obtain ⟨n, rfl⟩ : ∃ n : Nat, x = -(n : Int) := ⟨x.natAbs, by omega⟩
  rw [show (-(n : Int)).natAbs = n by omega]
  have hn : 1 ≤ n ∧ n ≤ 16777216 := by omega
  have q1 : 2 ^ (2 * n - 1).log2 ≤ 2 * n - 1 := Nat.log2_self_le (by omega)
  have hq : (2 * n - 1).log2 < 25 := (Nat.log2_lt (by omega)).2 (by omega)
  generalize (2 * n - 1).log2 = q at *
  have hd := Nat.two_pow_pos (q + 125)
  have e149 : (2 : Nat) ^ 149 = 2 ^ (24 - q) * 2 ^ (q + 125) := by rw [← Nat.pow_add]; congr 1; omega
  constructor
  · intro h; omega
  · intro h
    by_cases hk : q + 125 ≤ k
    · -- both are multiples of the spacing
      have ek : (2 : Nat) ^ k = 2 ^ (k - (q + 125)) * 2 ^ (q + 125) := by rw [← Nat.pow_add]; congr 1; omega
      rw [e149, ek] at h ⊢
      generalize (2 : Nat) ^ (q + 125) = d at *
      push_cast at h ⊢
      rw [← Int.mul_assoc, ← Int.mul_assoc] at h ⊢
      have := Int.lt_of_mul_lt_mul_right h (by omega)
      have := Int.mul_le_mul_of_nonneg_right (show -(n : Int) * 2 ^ (24 - q) + 1 ≤ m * 2 ^ (k - (q + 125)) by omega) (show (0 : Int) ≤ d by omega)
      rw [Int.add_mul, Int.one_mul] at this
      exact this
    · -- the other one is much closer to 0
      have b1 : 16777216 * 2 ^ k ≤ 2 ^ (q + 148) := by
        rw [show 16777216 = 2 ^ 24 from rfl, ← Nat.pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
      have b2 : -(2 ^ (q + 148) : Nat) ≤ m * (2 ^ k : Nat) := by
        have := Int.mul_le_mul_of_nonneg_right m1 (show (0 : Int) ≤ (2 ^ k : Nat) by omega)
        omega
      have b3 : 2 ^ (q + 148) + 2 ^ (q + 125) ≤ n * 2 ^ 149 := by
        have c2 : 2 ^ (q + 125) ≤ 2 ^ 149 := Nat.pow_le_pow_right (by omega) (by omega)
        cases q with
        | zero =>
          have : 2 ^ (0 + 148) + 2 ^ (0 + 125) ≤ 1 * 2 ^ 149 := by decide
          exact Nat.le_trans this (Nat.mul_le_mul_right _ hn.1)
        | succ q =>
          have c1 : 2 ^ (q + 1 + 148) = 2 ^ q * 2 ^ 149 := by rw [show q + 1 + 148 = q + 149 by omega, Nat.pow_add]
          have c3 : (2 ^ q + 1) * 2 ^ 149 ≤ n * 2 ^ 149 := Nat.mul_le_mul_right _ (by rw [Nat.pow_succ] at q1; omega)
          rw [Nat.add_mul, Nat.one_mul] at c3
          rw [c1]
          exact Nat.le_trans (Nat.add_le_add_left c2 _) c3
      have b4 : (n * 2 ^ 149 : Nat) = (n : Int) * (2 ^ 149 : Nat) := Int.natCast_mul _ _
      generalize (2 : Nat) ^ 149 = u at *
      generalize (2 : Nat) ^ (q + 148) = u2 at *
      generalize (2 : Nat) ^ (q + 125) = u3 at *
      rw [Int.neg_mul]
      omega

/-- **IEEE single precision** has all that is used about floats -/
def single : Floats where
  round := toSingle
  whole := fun _ h1 h2 => whole_single h1 h2
  pos := fun x h h0 => by
    obtain ⟨h1, h2⟩ := toSingle_near h
    have hp := pow_pos 149
    have hs : size (x * pow 149) = x * pow 149 := by unfold size; rw [ite_eq_left (Rat.mul_nonneg h0 (Rat.le_of_lt hp))]
    rw [hs] at h1 h2
    exact ⟨scale (by grind), scale (by grind)⟩
  neg := fun x h h0 => by
    obtain ⟨h1, h2⟩ := toSingle_near h
    have hp := pow_pos 149
    have hs : size (x * pow 149) = -(x * pow 149) := by
      have : x * pow 149 ≤ 0 := by have := Rat.mul_le_mul_of_nonneg_right h0 (Rat.le_of_lt hp); rwa [Rat.zero_mul] at this
      unfold size; split <;> grind
    rw [hs] at h1 h2
    exact ⟨scale (by grind), scale (by grind)⟩
  keeps := fun _ h => keeps_single h
  is := IsSingle
  next := nextSingle
  next_spec := fun _ h1 h2 _ hv => next_single h1 h2 hv

end MeasureProof
