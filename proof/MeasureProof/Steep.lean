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

/-! ## In quarters

The kernel needs much less memory for a quarter of the places in a lattice cell at once than for all of them. -/

/-- the same polynomial from `(i / 2, j / 2)` on -/
def move (i j : Nat) : Pe → Pe
  | num p n d => num p n d
  | .x => .add .x (num i 0 2)
  | .y => .add .y (num j 0 2)
  | add a b => .add (a.move i j) (b.move i j)
  | sub a b => .sub (a.move i j) (b.move i j)
  | mul a b => .mul (a.move i j) (b.move i j)

theorem val_move (i j : Nat) (x y : Rat) : ∀ e : Pe, (e.move i j).val x y = e.val (x + (i : Rat) / 2) (y + (j : Rat) / 2)
  | num _ _ _ => rfl
  | .x => by show x + ((i : Rat) - (0 : Nat)) / (2 : Nat) = _; rw [show ((0 : Nat) : Rat) = 0 from rfl, show ((2 : Nat) : Rat) = 2 from rfl]; show _ = x + (i : Rat) / 2; grind
  | .y => by show y + ((j : Rat) - (0 : Nat)) / (2 : Nat) = _; rw [show ((0 : Nat) : Rat) = 0 from rfl, show ((2 : Nat) : Rat) = 2 from rfl]; show _ = y + (j : Rat) / 2; grind
  | add a b => by show (a.move i j).val x y + (b.move i j).val x y = _; rw [val_move i j x y a, val_move i j x y b]; rfl
  | sub a b => by show (a.move i j).val x y - (b.move i j).val x y = _; rw [val_move i j x y a, val_move i j x y b]; rfl
  | mul a b => by show (a.move i j).val x y * (b.move i j).val x y = _; rw [val_move i j x y a, val_move i j x y b]; rfl

theorem total_move (i j : Nat) (x y : Rat) : ∀ es : List Pe, total (es.map (move i j)) x y = total es (x + (i : Rat) / 2) (y + (j : Rat) / 2)
  | [] => rfl
  | e :: es => by show ab ((e.move i j).val x y) + total (es.map (move i j)) x y = _; rw [val_move, total_move i j x y es]; rfl

/-- is the total at most `p / q` in a quarter of the places from 0 to 1? -/
noncomputable def quarter (p q : Nat) (es : List Pe) (i j : Nat) : Bool := small 64 64 p q 14 5 5 (es.map (move i j))

theorem quarters {p q : Nat} {es : List Pe} (h : ∀ i < 2, ∀ j < 2, quarter p q es i j = true) {x y : Rat} (x0 : 0 ≤ x) (x1 : x ≤ 1) (y0 : 0 ≤ y) (y1 : y ≤ 1) : total es x y ≤ (p : Rat) / q := by
  have half : ∀ x : Rat, 0 ≤ x → x ≤ 1 → ∃ i < 2, 0 ≤ x - ((i : Nat) : Rat) / 2 ∧ x - ((i : Nat) : Rat) / 2 ≤ 1 / 2 := fun x h0 h1 => by
    rcases Rat.le_total (a := x) (b := 1 / 2) with h | h
    · exact ⟨0, by decide, by rw [show ((0 : Nat) : Rat) = 0 from rfl]; grind, by rw [show ((0 : Nat) : Rat) = 0 from rfl]; grind⟩
    · exact ⟨1, by decide, by rw [show ((1 : Nat) : Rat) = 1 from rfl]; grind, by rw [show ((1 : Nat) : Rat) = 1 from rfl]; grind⟩
  obtain ⟨i, hi, i0, i1⟩ := half x x0 x1
  obtain ⟨j, hj, j0, j1⟩ := half y y0 y1
  have e32 : ((2 ^ 5 : Nat) : Rat) = 32 := rfl
  have e64 : ((64 : Nat) : Rat) = 64 := rfl
  have := small_spec (h i hi j hj) (x := x - (i : Rat) / 2) (y := y - (j : Rat) / 2) i0 (by rw [e32, e64]; grind) j0 (by rw [e32, e64]; grind)
  rwa [total_move, show x - (i : Rat) / 2 + (i : Rat) / 2 = x by grind, show y - (j : Rat) / 2 + (j : Rat) / 2 = y by grind] at this
end Pe

theorem same_00 : Pe.quarter 13 2 (Pe.slopeP Pe.one) 0 0 = true := by decide +kernel
theorem same_01 : Pe.quarter 13 2 (Pe.slopeP Pe.one) 0 1 = true := by decide +kernel
theorem same_10 : Pe.quarter 13 2 (Pe.slopeP Pe.one) 1 0 = true := by decide +kernel
theorem same_11 : Pe.quarter 13 2 (Pe.slopeP Pe.one) 1 1 = true := by decide +kernel
theorem opposite_00 : Pe.quarter 13 2 (Pe.slopeP (.num 0 1 1)) 0 0 = true := by decide +kernel
theorem opposite_01 : Pe.quarter 13 2 (Pe.slopeP (.num 0 1 1)) 0 1 = true := by decide +kernel
theorem opposite_10 : Pe.quarter 13 2 (Pe.slopeP (.num 0 1 1)) 1 0 = true := by decide +kernel
theorem opposite_11 : Pe.quarter 13 2 (Pe.slopeP (.num 0 1 1)) 1 1 = true := by decide +kernel

theorem slope_same : ∀ i < 2, ∀ j < 2, Pe.quarter 13 2 (Pe.slopeP Pe.one) i j = true
  | 0, _, 0, _ => same_00 | 0, _, 1, _ => same_01 | 1, _, 0, _ => same_10 | 1, _, 1, _ => same_11
theorem slope_opposite : ∀ i < 2, ∀ j < 2, Pe.quarter 13 2 (Pe.slopeP (.num 0 1 1)) i j = true
  | 0, _, 0, _ => opposite_00 | 0, _, 1, _ => opposite_01 | 1, _, 0, _ => opposite_10 | 1, _, 1, _ => opposite_11

end MeasureProof
