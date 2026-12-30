import MeasureProof.Single
import MeasureProof.Weights

/-! # Rounding

The C code calculates with floats, and in a few places with doubles. Here every operation can give any number that is close enough to the exact
result (`Rounds`), so what is proven holds for the rounding of IEEE 754, but also for any other way to break ties. A compiler can also turn a product
and a sum into one operation that rounds only once (tile.c is compiled like that), so a product can be exact as well.

The calculations are written as programs over the operations in `Arith`. With `all` they give all results that are possible, which is what the proofs
are about. With `one` they give the one that a processor gets, and Replay.lean compares that with the C code. -/

namespace MeasureProof

/-- 2^-24, the most that rounding changes a number, as a part of it -/
def u : Rat := 1 / 16777216

/-- `r` is `x` rounded to a float: for a number up to 2^e the error is at most 2^(e - 25). Only used for numbers up to 2^32 -/
def Rounds (x r : Rat) : Prop := ∀ k ≤ 52, ab x ≤ (2 ^ k : Nat) / 1048576 → ab (r - x) ≤ (2 ^ k : Nat) / 1048576 / 33554432

/-- the same for doubles, but not as exact as it could be for small numbers -/
def Rounds2 (x r : Rat) : Prop := ab (r - x) ≤ (ab x + 1) / 9007199254740992

/-- rounding never crosses 0 or 1, which are both a float and a double -/
def KeepsEnds (x r : Rat) : Prop := (0 ≤ x → 0 ≤ r) ∧ (x ≤ 1 → r ≤ 1)

/-- the operations. What they give is in `m`: one number or a set of them. `frac` and `frac2` are `sub` and `sub2` as well, for `a - b` where `b` is the
whole number before `a`: with doubles the result stays from 0 to 1, and with floats, for `a` from 0 on, it is exact -/
structure Arith (m : Type → Type) where
  add : Rat → Rat → m Rat
  sub : Rat → Rat → m Rat
  mul : Rat → Rat → m Rat
  div : Rat → Rat → m Rat
  /-- a double as a float -/
  float : Rat → m Rat
  /-- the same with doubles -/
  add2 : Rat → Rat → m Rat
  sub2 : Rat → Rat → m Rat
  mul2 : Rat → Rat → m Rat
  /-- `2^k` times a number, which is exact -/
  twice : Nat → Rat → m Rat
  frac : Rat → Rat → m Rat
  frac2 : Rat → Rat → m Rat

/-- a set of numbers, or of other things -/
def Can (α : Type) := α → Prop

instance : Monad Can where
  pure a := fun b => b = a
  bind x f := fun b => ∃ a, x a ∧ f a b

/-- adding 0 changes nothing -/
def Sum (a b r : Rat) : Prop := Rounds (a + b) r ∧ (a = 0 → r = b) ∧ (b = 0 → r = a)

/-- all that is possible -/
def all : Arith Can where
  add a b := Sum a b
  sub a b := Rounds (a - b)
  mul a b := fun r => r = a * b ∨ Rounds (a * b) r
  div a b := Rounds (a / b)
  float a := fun r => Rounds a r ∧ KeepsEnds a r
  add2 a b := fun r => Rounds2 (a + b) r ∧ (a = 0 → r = b)
  sub2 a b := Rounds2 (a - b)
  mul2 a b := fun r => Rounds2 (a * b) r ∧ (a = 0 → r = 0)
  twice k a := fun r => r = (2 ^ k : Nat) * a
  frac a b := fun r => r = a - b
  frac2 a b := fun r => Rounds2 (a - b) r ∧ KeepsEnds (a - b) r

/-- a number rounded to a double, with ties to the even one. (Not for numbers under 2^-1022) -/
def toDouble (x : Rat) : Rat := let y := x * pow 1100; let e := (size y).floor.toNat.log2 - 52; nearest (y / pow e) * pow e / pow 1100

def quickDouble (x : Rat) : Rat := quickly 52 1100 x
@[csimp] theorem toDouble_quick : @toDouble = @quickDouble := funext fun x => quickly_eq 52 1100 x

/-- what a processor gets, without operations that are put together. A sum with 0, `twice` and `frac` are exact for floats, so they aren't rounded here, and that is
the same (`one_ieee`) -/
def one : Arith Id where
  add a b := if a = 0 then b else if b = 0 then a else toSingle (a + b)
  sub a b := toSingle (a - b)
  mul a b := toSingle (a * b)
  div a b := toSingle (a / b)
  float a := toSingle a
  add2 a b := if a = 0 then b else toDouble (a + b)
  sub2 a b := toDouble (a - b)
  mul2 a b := toDouble (a * b)
  twice k a := ((2 ^ k : Nat) : Rat) * a
  frac a b := a - b
  frac2 a b := toDouble (a - b)

/-! ## Floats round like that -/

theorem size_ab (y : Rat) : size y = ab y := by unfold size ab; rfl

theorem pow_le {a b : Nat} (h : pow a ≤ pow b) : a ≤ b := by
  unfold pow at h
  have : 2 ^ a ≤ 2 ^ b := by exact_mod_cast h
  exact (Nat.pow_le_pow_iff_right (by decide)).1 this
theorem le_pow {a b : Nat} (h : a ≤ b) : pow a ≤ pow b := by unfold pow; exact_mod_cast Nat.pow_le_pow_right (by decide) h
theorem pow_lt {a b : Nat} (h : pow a < pow b) : a < b := by
  rcases Nat.lt_or_ge a b with h1 | h1
  · exact h1
  · have := le_pow h1; grind

/-- **The floats of IEEE 754 are near enough** -/
theorem near_single (x : Rat) : Rounds x (toSingle x) := by
  intro k hk hx
  have P := pow_pos 149
  have e129 : ((2 ^ k : Nat) : Rat) / 1048576 * pow 149 = pow (k + 129) := by
    rw [pow_add, show pow 149 = 1048576 * pow 129 by decide +kernel, show ((2 ^ k : Nat) : Rat) = pow k from rfl]; grind
  have e104 : ((2 ^ k : Nat) : Rat) / 1048576 / 33554432 * pow 149 = pow (k + 104) := by
    rw [pow_add, show pow 149 = 1048576 * 33554432 * pow 104 by decide +kernel, show ((2 ^ k : Nat) : Rat) = pow k from rfl]; grind
  have pos : (0 : Rat) ≤ (2 ^ k : Nat) := by exact_mod_cast Nat.zero_le _
  have hy : size (x * pow 149) ≤ pow (k + 129) := by
    rw [size_ab, ab_mul, ab_of_nonneg (Rat.le_of_lt P), ← e129]; exact Rat.mul_le_mul_of_nonneg_right hx (Rat.le_of_lt P)
  have he := expo_spec (x * pow 149)
  -- the distance between two floats, or it is a power of 2 itself
  have small : toSingle x = x ∨ pow (expo (x * pow 149)) ≤ pow (k + 105) := by
    rcases he with h | h
    · exact Or.inr (le_pow (by omega))
    · rcases Rat.le_total (a := pow (k + 129)) (b := size (x * pow 149)) with h1 | h1
      · have e : size (x * pow 149) = pow (k + 129) := by grind
        have h2 := pow_le (Rat.le_trans h.2 hy)
        have : ∃ n : Int, x * pow 149 = n * pow (k + 129) := by
          unfold size at e; split at e
          · exact ⟨1, by rw [e]; grind⟩
          · exact ⟨-1, by push_cast; grind⟩
        obtain ⟨n, hn⟩ := this
        exact Or.inl (toSingle_exact (split_pow hn (by omega)))
      · rcases Nat.lt_or_ge (expo (x * pow 149) + 23) (k + 129) with h2 | h2
        · exact Or.inr (le_pow (by omega))
        · have h3 := le_pow h2
          have e : size (x * pow 149) = pow (k + 129) := by have := h.2; grind
          have : ∃ n : Int, x * pow 149 = n * pow (k + 129) := by
            unfold size at e; split at e
            · exact ⟨1, by rw [e]; grind⟩
            · exact ⟨-1, by push_cast; grind⟩
          obtain ⟨n, hn⟩ := this
          exact Or.inl (toSingle_exact (split_pow hn (by have := pow_le (Rat.le_trans h.2 hy); omega)))
  rcases small with h | h
  · rw [h, show x - x = 0 by grind, ab_zero]; grind
  · generalize hxy : x * pow 149 = y at *
    have hz : toSingle x * pow 149 = nearest (y / pow (expo y)) * pow (expo y) := by unfold toSingle; rw [hxy, div_mul]
    have n := nearest_near (y / pow (expo y))
    have E := pow_pos (expo y)
    have h1 : ab (toSingle x * pow 149 - y) ≤ pow (expo y) / 2 := by
      have a := Rat.mul_le_mul_of_nonneg_right n.1 (Rat.le_of_lt E); have b := Rat.mul_le_mul_of_nonneg_right n.2 (Rat.le_of_lt E)
      rw [show ∀ a b c : Rat, (a - b) * c = a * c - b * c from fun a b c => by grind, div_mul] at a; rw [Rat.add_mul, div_mul] at b
      rw [hz, ab_le]; constructor <;> grind
    have e1 : ab (toSingle x - x) * pow 149 = ab (toSingle x * pow 149 - y) := by
      have e : ab (toSingle x - x) * pow 149 = ab (toSingle x - x) * ab (pow 149) := by rw [ab_of_nonneg (Rat.le_of_lt P)]
      rw [e, ← ab_mul, show (toSingle x - x) * pow 149 = toSingle x * pow 149 - x * pow 149 by grind, hxy]
    refine scale ?_
    rw [e1, e104]
    have e2 : pow (k + 105) = 2 * pow (k + 104) := by rw [show k + 105 = 1 + (k + 104) by omega, pow_add]; rfl
    grind

/-! ## What that means -/

/-- a bit more than any error of a number near 0 -/
def speck : Rat := 1 / 35184372088832

/-- the error is at most `u` times the number -/
theorem Rounds.part {x r : Rat} (h : Rounds x r) (hx : ab x ≤ 4294967296) : ab (r - x) ≤ u * ab x + speck := by
  have key : ∀ k ≤ 52, ab x ≤ (2 ^ k : Nat) / 1048576 → ∃ j ≤ 52, ab x ≤ (2 ^ j : Nat) / 1048576 ∧ (j = 0 ∨ ((2 ^ j : Nat) : Rat) / 1048576 / 2 ≤ ab x) := by
    intro k
    induction k with
    | zero => intro _ h; exact ⟨0, by omega, h, Or.inl rfl⟩
    | succ k ih =>
      intro hk h
      rcases Rat.le_total (a := ab x) (b := (2 ^ k : Nat) / 1048576) with h1 | h1
      · exact ih (by omega) h1
      · refine ⟨k + 1, hk, h, Or.inr ?_⟩
        have e : ((2 ^ (k + 1) : Nat) : Rat) = 2 * (2 ^ k : Nat) := by rw [Nat.pow_succ]; push_cast; grind
        rw [e]; grind
  obtain ⟨j, j1, j2, j3⟩ := key 52 (by omega) (by rw [show ((2 ^ 52 : Nat) : Rat) / 1048576 = 4294967296 by decide +kernel]; exact hx)
  have := h j j1 j2
  have := ab_nonneg x
  unfold u speck
  rcases j3 with h0 | h0
  · subst h0
    have e : ((2 ^ 0 : Nat) : Rat) = 1 := rfl
    rw [e] at this; grind
  · grind

theorem near_of_exact {x r : Rat} (h : r = x ∨ Rounds x r) (hx : ab x ≤ 4294967296) : ab (r - x) ≤ u * ab x + speck := by
  rcases h with h | h
  · rw [h, show x - x = 0 by grind, ab_zero]
    have := ab_nonneg x; unfold u speck; grind
  · exact h.part hx

/-! ## Expressions with one variable

`Ex.box` finds what an expression can be for all numbers from `l` to `h`, and how much rounding can change it. -/

inductive Ex where
  | x | num (q : Rat) | add (a b : Ex) | sub (a b : Ex) | mul (a b : Ex)

namespace Ex

def val (x : Rat) : Ex → Rat
  | .x => x | .num q => q | .add a b => a.val x + b.val x | .sub a b => a.val x - b.val x | .mul a b => a.val x * b.val x

/-- what can come out -/
def run (x : Rat) : Ex → Rat → Prop
  | .x, r => r = x | .num q, r => r = q
  | .add a b, r => ∃ p q, a.run x p ∧ b.run x q ∧ Rounds (p + q) r
  | .sub a b, r => ∃ p q, a.run x p ∧ b.run x q ∧ Rounds (p - q) r
  | .mul a b, r => ∃ p q, a.run x p ∧ b.run x q ∧ (r = p * q ∨ Rounds (p * q) r)

structure Box where
  lo : Rat
  hi : Rat
  err : Rat

/-- `k` so that a number is at most `2 ^ (k - 20)`, from some number on down -/
def over (n d : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => if Nat.ble (n * 1048576) (2 ^ k * d) then over n d k else k + 1

def most (l h : Rat) : Rat := if -l ≤ h then h else -l

/-- an operation with these exact results, and inputs that are this far off -/
def round (l h e : Rat) : Option Box :=
  let m := most l h + e
  if Nat.ble m.num.toNat (64 * m.den) then some ⟨l, h, e + (2 ^ over m.num.toNat m.den 26 : Nat) / 35184372088832⟩ else none

def box (l h : Rat) : Ex → Option Box
  | .x => some ⟨l, h, 0⟩
  | .num q => some ⟨q, q, 0⟩
  | .add a b => match a.box l h, b.box l h with
    | some a, some b => round (a.lo + b.lo) (a.hi + b.hi) (a.err + b.err)
    | _, _ => none
  | .sub a b => match a.box l h, b.box l h with
    | some a, some b => round (a.lo - b.hi) (a.hi - b.lo) (a.err + b.err)
    | _, _ => none
  | .mul a b => match a.box l h, b.box l h with
    | some a, some b =>
      let p := a.lo * b.lo; let q := a.lo * b.hi; let r := a.hi * b.lo; let s := a.hi * b.hi
      round (min (min p q) (min r s)) (-min (min (-p) (-q)) (min (-r) (-s))) (most a.lo a.hi * b.err + most b.lo b.hi * a.err + a.err * b.err)
    | _, _ => none

/-- what is right for all `x` of the box -/
def Holds (b : Box) (v : Rat) (r : Rat → Prop) : Prop := b.lo ≤ v ∧ v ≤ b.hi ∧ ∀ w, r w → ab (w - v) ≤ b.err

theorem most_ge {l h v : Rat} (h0 : l ≤ v) (h1 : v ≤ h) : ab v ≤ most l h := by unfold most; rw [ab_le]; split <;> constructor <;> grind

theorem le_whole {m : Rat} {a b : Nat} (hb : 0 < b) (h : m.num.toNat * b ≤ a * m.den) : m ≤ (a : Rat) / b := by
  have b0 : (0 : Rat) < b := by exact_mod_cast hb
  have d0 : (0 : Rat) < m.den := by exact_mod_cast m.den_pos
  have e : m * m.den = m.num := by
    have h : (m.num : Rat) / m.den = m := by rw [← Rat.mkRat_eq_div, Rat.mkRat_self]
    have h2 : (m.num : Rat) / m.den * m.den = m.num := Rat.div_mul_cancel (by grind)
    rwa [h] at h2
  have h1 : (m.num : Rat) * b ≤ a * m.den := by
    have : m.num * b ≤ a * m.den := by
      have a1 : m.num ≤ (m.num.toNat : Int) := Int.self_le_toNat _
      have a2 : ((m.num.toNat * b : Nat) : Int) ≤ (a * m.den : Nat) := by exact_mod_cast h
      push_cast at a2
      exact Int.le_trans (Int.mul_le_mul_of_nonneg_right a1 (Int.natCast_nonneg b)) a2
    exact_mod_cast this
  refine le_of_mul_le (Rat.mul_pos b0 d0) ?_
  have e2 : (b : Rat) * m.den * (a / b) = a * m.den := by
    have : (a : Rat) / b * b = a := Rat.div_mul_cancel (by grind)
    grind
  rw [e2, show (b : Rat) * m.den * m = m * m.den * b by grind, e]; exact h1

theorem over_spec {m : Rat} : ∀ {k : Nat}, k ≤ 40 → m ≤ (2 ^ k : Nat) / 1048576 → ∃ j ≤ 40, over m.num.toNat m.den k = j ∧ m ≤ (2 ^ j : Nat) / 1048576 := by
  intro k
  induction k with
  | zero => intro _ h; exact ⟨0, by omega, rfl, h⟩
  | succ k ih =>
    intro hk h
    unfold over
    split
    · rename_i h1
      exact ih (by omega) (le_whole (b := 1048576) (by decide) (Nat.le_of_ble_eq_true h1))
    · exact ⟨k + 1, hk, rfl, h⟩

theorem round_spec {l h e v : Rat} {b : Box} (hb : round l h e = some b) (h0 : l ≤ v) (h1 : v ≤ h) :
    b.lo ≤ v ∧ v ≤ b.hi ∧ ∀ w r, ab (w - v) ≤ e → (r = w ∨ Rounds w r) → ab (r - v) ≤ b.err := by
  unfold round at hb
  dsimp only at hb
  split at hb
  · rename_i hm
    have hb := Option.some.inj hb
    subst hb
    refine ⟨h0, h1, fun w r hw hr => ?_⟩
    obtain ⟨j, j1, j2, j3⟩ := over_spec (m := most l h + e) (k := 26) (by omega) (by
      have := le_whole (b := 1) (by decide) (by rw [Nat.mul_one]; exact Nat.le_of_ble_eq_true hm)
      rw [show ((2 ^ 26 : Nat) : Rat) / 1048576 = ((64 : Nat) : Rat) / (1 : Nat) by decide +kernel]; exact this)
    dsimp only
    rw [j2]
    have a1 := ab_via r w v
    have a2 := ab_add (w - v) v
    rw [show w - v + v = w by grind] at a2
    have a3 := most_ge h0 h1
    rcases hr with h | h
    · rw [h, show w - w = 0 by grind, ab_zero] at a1
      have : (0 : Rat) ≤ (2 ^ j : Nat) := by exact_mod_cast Nat.zero_le _
      rw [h]; grind
    · have := h j (by omega) (by grind); grind
  · cases hb

theorem min_le1 (x y : Rat) : min x y ≤ x := by rcases min_cases x y with ⟨h, e⟩ | ⟨h, e⟩ <;> rw [e] <;> grind
theorem min_le2 (x y : Rat) : min x y ≤ y := by rcases min_cases x y with ⟨h, e⟩ | ⟨h, e⟩ <;> rw [e] <;> grind
theorem le_min {a x y : Rat} (h1 : a ≤ x) (h2 : a ≤ y) : a ≤ min x y := by rcases min_cases x y with ⟨h, e⟩ | ⟨h, e⟩ <;> rw [e] <;> assumption

theorem scale_between {c y l h : Rat} (h0 : l ≤ y) (h1 : y ≤ h) : min (c * l) (c * h) ≤ c * y := by
  rcases Rat.le_total (a := 0) (b := c) with hc | hc
  · exact Rat.le_trans (min_le1 _ _) (Rat.mul_le_mul_of_nonneg_left h0 hc)
  · have := Rat.mul_le_mul_of_nonneg_left h1 (show 0 ≤ -c by grind)
    exact Rat.le_trans (min_le2 _ _) (by grind)

theorem mul_between {a b l h l' h' : Rat} (a0 : l ≤ a) (a1 : a ≤ h) (b0 : l' ≤ b) (b1 : b ≤ h') :
    min (min (l * l') (l * h')) (min (h * l') (h * h')) ≤ a * b := by
  have s := scale_between (c := b) a0 a1
  rw [Rat.mul_comm b l, Rat.mul_comm b h, Rat.mul_comm b a] at s
  refine Rat.le_trans (le_min ?_ ?_) s
  · exact Rat.le_trans (min_le1 _ _) (scale_between b0 b1)
  · exact Rat.le_trans (min_le2 _ _) (scale_between b0 b1)

theorem box_spec {l h x : Rat} (h0 : l ≤ x) (h1 : x ≤ h) : ∀ {e : Ex} {b : Box}, e.box l h = some b → Holds b (e.val x) (e.run x) := by
  intro e
  induction e with
  | x => intro b hb; cases hb; exact ⟨h0, h1, fun w hw => by rw [show w = x from hw, show (Ex.x).val x = x from rfl, show x - x = 0 by grind, ab_zero]; exact Rat.le_refl⟩
  | num q => intro b hb; cases hb; exact ⟨Rat.le_refl, Rat.le_refl, fun w hw => by rw [show w = q from hw, show (Ex.num q).val x = q from rfl, show q - q = 0 by grind, ab_zero]; exact Rat.le_refl⟩
  | add a b iha ihb =>
    intro c hc
    unfold box at hc
    split at hc
    · rename_i p q hp hq
      obtain ⟨a0, a1, a2⟩ := iha hp; obtain ⟨b0, b1, b2⟩ := ihb hq
      obtain ⟨c0, c1, c2⟩ := round_spec hc (v := a.val x + b.val x) (by grind) (by grind)
      refine ⟨c0, c1, fun w ⟨v1, v2, h2, h3, h4⟩ => c2 (v1 + v2) w ?_ (Or.inr h4)⟩
      have e1 := a2 _ h2; have e2 := b2 _ h3
      rw [ab_le] at e1 e2 ⊢; constructor <;> grind
    · cases hc
  | sub a b iha ihb =>
    intro c hc
    unfold box at hc
    split at hc
    · rename_i p q hp hq
      obtain ⟨a0, a1, a2⟩ := iha hp; obtain ⟨b0, b1, b2⟩ := ihb hq
      obtain ⟨c0, c1, c2⟩ := round_spec hc (v := a.val x - b.val x) (by grind) (by grind)
      refine ⟨c0, c1, fun w ⟨v1, v2, h2, h3, h4⟩ => c2 (v1 - v2) w ?_ (Or.inr h4)⟩
      have e1 := a2 _ h2; have e2 := b2 _ h3
      rw [ab_le] at e1 e2 ⊢; constructor <;> grind
    · cases hc
  | mul a b iha ihb =>
    intro c hc
    unfold box at hc
    split at hc
    · rename_i p q hp hq
      obtain ⟨a0, a1, a2⟩ := iha hp; obtain ⟨b0, b1, b2⟩ := ihb hq
      have m1 := mul_between a0 a1 b0 b1
      have m2 := mul_between (a := a.val x) (b := -b.val x) a0 a1 (l' := -q.hi) (h' := -q.lo) (by grind) (by grind)
      have m3 : min (min (-(p.lo * q.lo)) (-(p.lo * q.hi))) (min (-(p.hi * q.lo)) (-(p.hi * q.hi))) ≤ a.val x * -b.val x := by
        refine Rat.le_trans (le_min (le_min ?_ ?_) (le_min ?_ ?_)) m2
        · exact Rat.le_trans (min_le1 _ _) (Rat.le_trans (min_le2 _ _) (by grind))
        · exact Rat.le_trans (min_le1 _ _) (Rat.le_trans (min_le1 _ _) (by grind))
        · exact Rat.le_trans (min_le2 _ _) (Rat.le_trans (min_le2 _ _) (by grind))
        · exact Rat.le_trans (min_le2 _ _) (Rat.le_trans (min_le1 _ _) (by grind))
      dsimp only at hc
      obtain ⟨c0, c1, c2⟩ := round_spec hc (v := a.val x * b.val x) m1 (by grind)
      refine ⟨c0, c1, fun w ⟨v1, v2, h2, h3, h4⟩ => c2 (v1 * v2) w ?_ h4⟩
      have e1 := a2 _ h2; have e2 := b2 _ h3
      have t1 := ab_mul_le (most_ge a0 a1) e2; have t2 := ab_mul_le (most_ge b0 b1) e1; have t3 := ab_mul_le e1 e2
      have s1 := ab_add (a.val x * (v2 - b.val x) + b.val x * (v1 - a.val x)) ((v1 - a.val x) * (v2 - b.val x))
      have s2 := ab_add (a.val x * (v2 - b.val x)) (b.val x * (v1 - a.val x))
      rw [show v1 * v2 - a.val x * b.val x = a.val x * (v2 - b.val x) + b.val x * (v1 - a.val x) + (v1 - a.val x) * (v2 - b.val x) by grind]
      grind
    · cases hc

/-- for the parts `i / n` to `(i + 1) / n`, `k` of them from `i0` on, the error is at most `t i` units of 1/100 `u` -/
def parts (e : Ex) (n : Nat) (t : Nat → Nat) (i0 k : Nat) : Bool :=
  (List.range' i0 k).all fun i => match e.box ((i : Rat) / n) (((i : Rat) + 1) / n) with
    | some b => decide (b.err ≤ (t i : Rat) / 100 * u)
    | none => false

theorem parts_spec {e : Ex} {n i0 k : Nat} {t : Nat → Nat} (h : e.parts n t i0 k = true) {i : Nat} (hi : i0 ≤ i ∧ i < i0 + k) {x : Rat} (h0 : (i : Rat) / n ≤ x) (h1 : x ≤ ((i : Rat) + 1) / n) {r : Rat}
    (hr : e.run x r) : ab (r - e.val x) ≤ (t i : Rat) / 100 * u := by
  have h := List.all_eq_true.1 h i (List.mem_range'_1.2 hi)
  split at h
  · rename_i b hb
    exact Rat.le_trans ((box_spec h0 h1 hb).2.2 r hr) (of_decide_eq_true h)
  · cases h

end Ex

end MeasureProof
