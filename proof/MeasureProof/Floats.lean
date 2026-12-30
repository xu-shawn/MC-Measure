/-! # Numbers in single precision

The C code compares and adds up floats. Here they are fractions, and `Floats` has what is used about the rounding. All of
it holds for IEEE floats that are rounded to the nearest one, as long as they are not under 2^-126 or infinite. -/

namespace MeasureProof

structure Floats where
  /-- the float that is closest to a number -/
  round : Rat → Rat
  /-- whole numbers up to 2^24 are floats -/
  whole : ∀ n : Int, -16777216 ≤ n → n ≤ 16777216 → round n = n
  /-- rounding changes a number by at most 2^-24 of it -/
  pos : ∀ x : Rat, 0 ≤ x → x - x / 16777216 ≤ round x ∧ round x ≤ x + x / 16777216
  neg : ∀ x : Rat, x ≤ 0 → x + x / 16777216 ≤ round x ∧ round x ≤ x - x / 16777216
  /-- which numbers are floats -/
  is : Rat → Prop
  /-- `nextafterf(x, 1)` for a float `x` under 1: the float that comes after it -/
  next : Rat → Rat
  next_spec : ∀ x v : Rat, is v → (next x ≤ v ↔ x < v)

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
