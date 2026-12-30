/-! # Numbers in single precision

The C code compares and adds up floats. Here they are fractions, and `Floats` has all that is used about the rounding.
`single` in Single.lean are the floats of IEEE 754, and it is proven there that they have these properties. Only numbers over
2^128, that are infinite in C, are not left out. Nothing here gets over 10^14. -/

namespace MeasureProof

/-- multiples of 2^-k -/
def On (k : Nat) (x : Rat) : Prop := ∃ n : Int, x * (2 ^ k : Nat) = n

structure Floats where
  /-- the float that is closest to a number -/
  round : Rat → Rat
  /-- whole numbers up to 2^24 are floats -/
  whole : ∀ n : Int, -16777216 ≤ n → n ≤ 16777216 → round n = n
  /-- rounding changes a number by at most 2^-24 of it. For numbers under 2^-126 that isn't true -/
  pos : ∀ x : Rat, On 100 x → 0 ≤ x → x - x / 16777216 ≤ round x ∧ round x ≤ x + x / 16777216
  neg : ∀ x : Rat, On 100 x → x ≤ 0 → x + x / 16777216 ≤ round x ∧ round x ≤ x - x / 16777216
  /-- a rounded number has no digits that it didn't have before -/
  keeps : ∀ x : Rat, On 50 x → On 50 (round x)
  /-- which numbers are floats -/
  is : Rat → Prop
  /-- `nextafterf(x, 1)` for a whole number `x` under 0: the float that comes after it -/
  next : Int → Rat
  next_spec : ∀ x : Int, -16777216 ≤ x → x < 0 → ∀ v, is v → (next x ≤ v ↔ (x : Rat) < v)

theorem On.int (k : Nat) (n : Int) : On k n := ⟨n * (2 ^ k : Nat), by push_cast; rfl⟩

theorem On.add {k : Nat} {x y : Rat} (hx : On k x) (hy : On k y) : On k (x + y) := by
  obtain ⟨n, hn⟩ := hx; obtain ⟨m, hm⟩ := hy
  exact ⟨n + m, by rw [Rat.add_mul, hn, hm]; push_cast; rfl⟩

theorem On.neg {k : Nat} {x : Rat} (hx : On k x) : On k (-x) := by
  obtain ⟨n, hn⟩ := hx
  exact ⟨-n, by rw [Rat.neg_mul, hn]; push_cast; rfl⟩

theorem On.more {k : Nat} {x : Rat} (hx : On k x) (m : Nat) : On (k + m) x := by
  obtain ⟨n, hn⟩ := hx
  exact ⟨n * (2 ^ m : Nat), by rw [Nat.pow_add]; push_cast; rw [← Rat.mul_assoc, ← hn]; push_cast; rfl⟩

namespace Floats
def add (F : Floats) (a b : Rat) : Rat := F.round (a + b)
def sub (F : Floats) (a b : Rat) : Rat := F.round (a - b)
def mul (F : Floats) (a b : Rat) : Rat := F.round (a * b)
end Floats

def vmax (a b : Rat) : Rat := if a > b then a else b
def vmin (a b : Rat) : Rat := if a < b then a else b

/-- a float is turned into a whole number by leaving out what is after the point -/
def trunc (x : Rat) : Int := if 0 ≤ x then x.floor else - (-x).floor

theorem trunc_mono {x y : Rat} (h : x ≤ y) : trunc x ≤ trunc y := by
  unfold trunc
  split <;> split
  · exact Rat.floor_monotone h
  · grind
  · have h1 : 0 ≤ (-x).floor := by rw [Rat.le_floor_iff]; grind
    have h2 : 0 ≤ y.floor := by rw [Rat.le_floor_iff]; grind
    omega
  · have := Rat.floor_monotone (show -y ≤ -x by grind)
    omega

theorem trunc_int (n : Int) : trunc (n : Rat) = n := by
  unfold trunc
  split
  · exact Rat.floor_intCast n
  · rw [show -(n : Rat) = ((-n : Int) : Rat) by grind, Rat.floor_intCast]; omega

/-- for a whole number over 0 that is the same as comparing the number itself -/
theorem trunc_ge_pos {x : Rat} {e : Int} (he : 0 < e) : e ≤ trunc x ↔ (e : Rat) ≤ x := by
  unfold trunc
  split
  · rw [Rat.le_floor_iff]
  · rename_i h
    have h1 : 0 ≤ (-x).floor := by rw [Rat.le_floor_iff]; grind
    have : (1 : Rat) ≤ e := by exact_mod_cast he
    constructor
    · intro; omega
    · intro; grind

/-- and for others everything over the number before it counts -/
theorem trunc_ge_nonpos {x : Rat} {e : Int} (he : e ≤ 0) : e ≤ trunc x ↔ (e : Rat) - 1 < x := by
  unfold trunc
  have h0 : (e : Rat) ≤ 0 := by exact_mod_cast he
  split
  · rename_i h
    have h1 : 0 ≤ x.floor := by rw [Rat.le_floor_iff]; grind
    constructor
    · intro; grind
    · intro; omega
  · have : (e ≤ -(-x).floor) ↔ ¬ (-e + 1 ≤ (-x).floor) := by omega
    rw [this, Rat.le_floor_iff]
    have e2 : ((-e + 1 : Int) : Rat) = -(e : Rat) + 1 := by push_cast; rfl
    rw [e2]
    constructor <;> intro h <;> grind

end MeasureProof
