import MeasureProof.Weights

/-! # How steep a noise can be: the calculation

The slope of the four parts of a noise around a place, as polynomials, and the most that they can add up to. Plane.lean says what it
means. -/

namespace MeasureProof

namespace Pe
def one : Pe := num 1 0 1
def half : Pe := num 1 0 2
def fadeP (e : Pe) : Pe := ((e.mul e).mul e).mul ((e.mul ((e.mul (num 6 0 1)).sub (num 15 0 1))).add (num 10 0 1))
def fade1P (e : Pe) : Pe := ((num 30 0 1).mul (e.mul e)).mul ((one.sub e).mul (one.sub e))
theorem val_one (x y : Rat) : one.val x y = 1 := by show (((1 : Nat) : Rat) - (0 : Nat)) / (1 : Nat) = 1; decide +kernel
theorem val_half (x y : Rat) : half.val x y = 1 / 2 := by show (((1 : Nat) : Rat) - (0 : Nat)) / (2 : Nat) = 1 / 2; decide +kernel
theorem val_nat (n : Nat) (x y : Rat) : (num n 0 1).val x y = n := by
  show ((n : Rat) - (0 : Nat)) / (1 : Nat) = n
  rw [show ((0 : Nat) : Rat) = 0 from rfl, show ((1 : Nat) : Rat) = 1 from rfl]; grind
theorem val_fade (e : Pe) (x y : Rat) : (fadeP e).val x y = fade (e.val x y) := by
  show e.val x y * e.val x y * e.val x y * (e.val x y * (e.val x y * (num 6 0 1).val x y - (num 15 0 1).val x y) + (num 10 0 1).val x y) = _
  rw [val_nat, val_nat, val_nat]; rfl
theorem val_fade1 (e : Pe) (x y : Rat) : (fade1P e).val x y = fade1 (e.val x y) := by
  show (num 30 0 1).val x y * (e.val x y * e.val x y) * ((one.val x y - e.val x y) * (one.val x y - e.val x y)) = _
  rw [val_nat, val_one]; rfl

/-- the weight, its slope and the distance for the lattice line before and the one after a place -/
def lineP (e : Pe) (far : Bool) : Pe × Pe × Pe :=
  if far then (fadeP e, fade1P e, e.sub one) else (one.sub (fadeP e), (num 0 0 1).sub (fade1P e), e)

/-- what the four lattice points around a place can add to the slope: `s` is 1 for moving by the same in both directions and -1 for opposite
directions -/
def cornerP (s : Pe) (i j : Bool) : List Pe :=
  let u := lineP x i
  let w := lineP y j
  -- u.1 = wt, u.2.1 = wt1, u.2.2 = distance
  [((u.1.add (u.2.2.mul u.2.1)).mul w.1).add (s.mul ((u.2.2.mul u.1).mul w.2.1)),
   (u.2.1.mul (w.2.2.mul w.1)).add (s.mul (u.1.mul (w.1.add (w.2.2.mul w.2.1)))),
   half.mul ((u.2.1.mul w.1).add (s.mul (u.1.mul w.2.1)))]

def slopeP (s : Pe) : List Pe := cornerP s false false ++ (cornerP s false true ++ (cornerP s true false ++ cornerP s true true))
end Pe

theorem slope_same : Pe.small 64 64 13 2 14 6 6 (Pe.slopeP Pe.one) = true := by decide +kernel
theorem slope_opposite : Pe.small 64 64 13 2 14 6 6 (Pe.slopeP (.num 0 1 1)) = true := by decide +kernel

end MeasureProof
