import MeasureProof.Quint

/-! # The polynomial of a block, as it is calculated

`fit_nodes` uses `through5` along x for 5 rows of nodes, and then along z for each of the 5 coefficients (`fitCo`). `poly` calculates its value for a cell.
`fit_off` is how far the coefficients are off, and `poly_off` the value. `through2` in Block.lean is the same without rounding. -/

namespace MeasureProof

section
variable {m : Type → Type} [Monad m] (A : Arith m)

def fivefold (f : Nat → m (Nat → Rat)) : m (Nat → Nat → Rat) := do
  let a ← f 0
  let b ← f 1
  let c ← f 2
  let d ← f 3
  let e ← f 4
  return fun j => match j with | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | _ => fun _ => 0

/-- the coefficients for the powers `l` of z and `k` of x. `g j k` is the node in row `j` and column `k` -/
def fitCo (q : Rat) (g : Nat → Nat → Rat) : m (Nat → Nat → Rat) := do
  let r ← fivefold fun j => through5 A q (g j)
  let c ← fivefold fun k => through5 A q fun j => r j k
  return fun l k => c k l

/-- one step of a polynomial -/
def step (y x c : Rat) : m Rat := do A.add (← A.mul y x) c
def row (c : Nat → Rat) (x : Rat) : m Rat := do step A (← step A (← step A (← step A (c 4) x (c 3)) x (c 2)) x (c 1)) x (c 0)
/-- `poly` for a cell -/
def poly (c : Nat → Nat → Rat) (x z : Rat) : m Rat := do
  let r ← step A 0 z (← row A (c 4) x)
  let r ← step A r z (← row A (c 3) x)
  let r ← step A r z (← row A (c 2) x)
  let r ← step A r z (← row A (c 1) x)
  step A r z (← row A (c 0) x)
end

theorem fivefold_spec {f : Nat → Can (Nat → Rat)} {r : Nat → Nat → Rat} (h : fivefold f r) : ∀ j < 5, f j (r j) := by
  obtain ⟨a, h0, b, h1, c, h2, d, h3, e, h4, rfl⟩ := h
  intro j hj
  rcases five_cases hj with rfl | rfl | rfl | rfl | rfl <;> assumption

/-! ## The coefficients -/

/-- 5 x 5 nodes that are close to a plane, see `Five` -/
structure Nodes5 (g : Nat → Nat → Rat) (s A B : Rat) : Prop where
  rows : ∀ j < 5, Five (g j) s A B
  cols : ∀ k < 5, Five (fun j => g j k) s A B

/-- what the coefficients of the first direction are off by, the most that they can be, and the most for the sums in the second direction -/
def firstEst (q s A B : Rat) : Nat → Est := coEst q s (min (2 * s) (2 * A)) (min (2 * s) (4 * A)) (comboMost s A B)
def nextMost (q s A B : Rat) (k : Nat) : Rat := comboMost s A B k * part5 q k + (firstEst q s A B k).e
def nextSum (q s A B : Rat) (k l : Nat) : Rat := min (weigh l * comboMost s A B k) (weigh k * comboMost s A B l) * part5 q k + weigh l * (firstEst q s A B k).e
/-- the coefficient for the power `l` of z and `k` of x -/
def fitEst (q s A B : Rat) (l k : Nat) : Est := let t := nextMost q s A B k; coEst q t (2 * t) (2 * t) (nextSum q s A B k) l
def fitFits (q s A B : Rat) : Bool := coFits q s (min (2 * s) (2 * A)) (min (2 * s) (4 * A)) (comboMost s A B) &&
  [0, 1, 2, 3, 4].all fun k => let t := nextMost q s A B k; coFits q t (2 * t) (2 * t) (nextSum q s A B k)

/-- what the errors of the first direction can add, for places up to 2 (8 cells) from the middle -/
def firstOff (q s A B : Rat) : Rat := gain (if q = 1 then 2 else 1) * sum 5 fun k => (firstEst q s A B k).e * power 2 k

/-- the polynomial with these coefficients -/
def powers (c : Nat → Nat → Rat) (x z : Rat) : Rat := sum 5 fun l => (sum 5 fun k => c l k * power x k) * power z l

theorem part5_pos {q : Rat} (hq : q = 1 / 2 ∨ q = 1) (l : Nat) : 0 ≤ part5 q l := by unfold part5; rcases hq with rfl | rfl <;> split <;> decide +kernel

theorem power_le {x X : Rat} (h : ab x ≤ X) : ∀ k, ab (power x k) ≤ power X k
  | 0 => by show ab 1 ≤ 1; decide +kernel
  | k + 1 => ab_mul_le (power_le h k) h

theorem Five.ends {g : Nat → Rat} {s A B : Rat} (h : Five g s A B) : ab (g 3 - g 1) ≤ min (2 * s) (2 * A) ∧ ab (g 4 - g 0) ≤ min (2 * s) (4 * A) := by
  have a0 := h.slope 0 (by omega); have a1 := h.slope 1 (by omega); have a2 := h.slope 2 (by omega); have a3 := h.slope 3 (by omega)
  simp only [Nat.zero_add, Nat.reduceAdd] at a0 a1 a2 a3
  have m0 := h.most 0 (by omega); have m1 := h.most 1 (by omega); have m3 := h.most 3 (by omega); have m4 := h.most 4 (by omega)
  have t1 := ab_sub (g 3) (g 1); have t2 := ab_sub (g 4) (g 0)
  have s1 := ab_add (g 3 - g 2) (g 2 - g 1); have s2 := ab_add (g 4 - g 3) (g 3 - g 2 + (g 2 - g 1) + (g 1 - g 0)); have s3 := ab_add (g 3 - g 2 + (g 2 - g 1)) (g 1 - g 0)
  rw [show g 3 - g 2 + (g 2 - g 1) = g 3 - g 1 by grind] at s1 s2 s3
  rw [show g 4 - g 3 + (g 3 - g 1 + (g 1 - g 0)) = g 4 - g 0 by grind] at s2
  constructor
  · rcases min_cases (2 * s) (2 * A) with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> grind
  · rcases min_cases (2 * s) (4 * A) with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> grind

/-- **The coefficients of a block**: they are near some exact ones, and those belong to a polynomial that is near the one through the nodes -/
theorem fit_off {q s A B : Rat} {g c : Nat → Nat → Rat} (hq : q = 1 / 2 ∨ q = 1) (hg : Nodes5 g s A B) (hf : fitFits q s A B = true) (h : fitCo all q g c) :
    ∃ C : Nat → Nat → Rat, (∀ l < 5, ∀ k < 5, (fitEst q s A B l k).Of (c l k) (C l k)) ∧
      ∀ x z, ab x ≤ 2 → ab z ≤ 2 → ab (powers C x z - through2 g (q * x) (q * z)) ≤ firstOff q s A B := by
  obtain ⟨r, h1, d, h2, rfl⟩ := h
  have h1 := fivefold_spec h1; have h2 := fivefold_spec h2
  unfold fitFits at hf
  rw [Bool.and_eq_true, List.all_eq_true] at hf
  obtain ⟨f1, f2⟩ := hf
  have R1 : ∀ j < 5, ∀ k < 5, (firstEst q s A B k).Of (r j k) (combo k (g j) * part5 q k) := fun j hj k hk =>
    through5_off hq (hg.rows j hj).most (hg.rows j hj).ends.1 (hg.rows j hj).ends.2 (fun l hl => (hg.rows j hj).combo hl) f1 (h1 j hj) k hk
  have s0 : 0 ≤ s := Rat.le_trans (ab_nonneg _) ((hg.rows 0 (by omega)).most 0 (by omega))
  have e0 : ∀ k < 5, 0 ≤ (firstEst q s A B k).e := fun k hk => (R1 0 (by omega) k hk).e0
  have cm : ∀ k < 5, 0 ≤ comboMost s A B k := fun k hk => Rat.le_trans (ab_nonneg _) ((hg.rows 0 (by omega)).combo hk)
  have most : ∀ j < 5, ∀ k < 5, ab (r j k) ≤ nextMost q s A B k := by
    intro j hj k hk
    have a := (R1 j hj k hk).off; have b := ab_mul_le ((hg.rows j hj).combo hk) (show ab (part5 q k) ≤ part5 q k by rw [ab_of_nonneg (part5_pos hq k)]; exact Rat.le_refl)
    have := ab_add (combo k (g j) * part5 q k) (r j k - combo k (g j) * part5 q k)
    rw [show combo k (g j) * part5 q k + (r j k - combo k (g j) * part5 q k) = r j k by grind] at this
    unfold nextMost; grind
  have sums : ∀ k < 5, ∀ l < 5, ab (combo l fun j => r j k) ≤ nextSum q s A B k l := by
    intro k hk l hl
    have e : (combo l fun j => r j k) = (combo l fun j => combo k (g j)) * part5 q k + combo l fun j => r j k - combo k (g j) * part5 q k := by
      rw [← combo_mul, ← combo_add]; congr 1; funext j; grind
    have a := combo_weigh (g := fun j => r j k - combo k (g j) * part5 q k) (s := (firstEst q s A B k).e) (fun j hj => (R1 j hj k hk).off) hl
    have b1 := combo_weigh (g := fun j => combo k (g j)) (s := comboMost s A B k) (fun j hj => (hg.rows j hj).combo hk) hl
    have b2 := combo_weigh (g := fun p => combo l fun j => g j p) (s := comboMost s A B l) (fun p hp => (hg.cols p hp).combo hl) hk
    rw [← combo_comm] at b2
    have b : ab (combo l fun j => combo k (g j)) ≤ min (weigh l * comboMost s A B k) (weigh k * comboMost s A B l) := by
      rcases min_cases (weigh l * comboMost s A B k) (weigh k * comboMost s A B l) with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> assumption
    have b := ab_mul_le b (show ab (part5 q k) ≤ part5 q k by rw [ab_of_nonneg (part5_pos hq k)]; exact Rat.le_refl)
    rw [e]
    have := ab_add ((combo l fun j => combo k (g j)) * part5 q k) (combo l fun j => r j k - combo k (g j) * part5 q k)
    unfold nextSum; grind
  have diff : ∀ k < 5, ∀ {i j : Nat}, i < 5 → j < 5 → ab (r i k - r j k) ≤ 2 * nextMost q s A B k := by
    intro k hk i j hi hj; have := ab_sub (r i k) (r j k); have := most i hi k hk; have := most j hj k hk; grind
  refine ⟨fun l k => (combo l fun j => r j k) * part5 q l, fun l hl k hk => ?_, fun x z hx hz => ?_⟩
  · have f := f2 k (by rcases five_cases hk with rfl | rfl | rfl | rfl | rfl <;> decide)
    exact through5_off (g := fun j => r j k) hq (fun j hj => most j hj k hk) (diff k hk (by omega) (by omega)) (diff k hk (by omega) (by omega)) (sums k hk) f (h2 k hk) l hl
  · -- first the sum over the powers of z
    have e1 : powers (fun l k => (combo l fun j => r j k) * part5 q l) x z = sum 5 fun j => (sum 5 fun k => r j k * power x k) * lag j (q * z) := by
      have a := powers_through (fun j => sum 5 fun k => r j k * power x k) q z
      rw [← a]; unfold powers
      refine sum_congr fun l _ => ?_
      congr 1
      unfold combo
      rw [← sum_mul_right]
      simp only [← sum_mul_right, ← sum_mul]
      rw [sum_comm]
      exact sum_congr fun j _ => sum_congr fun k _ => by grind
    have e2 : through2 g (q * x) (q * z) = sum 5 fun j => (sum 5 fun k => combo k (g j) * part5 q k * power x k) * lag j (q * z) := by
      unfold through2
      refine sum_congr fun j _ => ?_
      rw [powers_through, ← sum_mul_right]
      exact sum_congr fun k _ => by grind
    rw [e1, e2, ← sum_sub]
    have row : ∀ j < 5, ab ((sum 5 fun k => r j k * power x k) - sum 5 fun k => combo k (g j) * part5 q k * power x k) ≤ sum 5 fun k => (firstEst q s A B k).e * power 2 k := by
      intro j hj
      rw [← sum_sub]
      refine Rat.le_trans (ab_sum _ _) (sum_le fun k hk => ?_)
      have := ab_mul_le (R1 j hj k hk).off (power_le hx k)
      rwa [show (r j k - combo k (g j) * part5 q k) * power x k = r j k * power x k - combo k (g j) * part5 q k * power x k by grind] at this
    refine Rat.le_trans (ab_sum _ _) (Rat.le_trans (sum_le (g := fun j => (sum 5 fun k => (firstEst q s A B k).e * power 2 k) * ab (lag j (q * z))) fun j hj => ?_) ?_)
    · have := ab_mul_le (row j hj) (Rat.le_refl (a := ab (lag j (q * z))))
      rwa [show ∀ a b c : Rat, (a - b) * c = a * c - b * c from fun a b c => by grind] at this
    · rw [sum_mul]
      have p0 : 0 ≤ sum 5 fun k => (firstEst q s A B k).e * power 2 k :=
        sum_nonneg fun k hk => Rat.mul_nonneg (e0 k hk) (Rat.le_trans (ab_nonneg _) (power_le (show ab 2 ≤ 2 by decide +kernel) k))
      have G : (sum 5 fun j => ab (lag j (q * z))) ≤ gain (if q = 1 then 2 else 1) := by
        rcases hq with rfl | rfl
        · rw [ite_eq_right (by decide +kernel)]
          exact lag_gain (Or.inl rfl) (by rw [ab_mul_nonneg (by decide +kernel), show ((1 : Nat) : Rat) = 1 from rfl]; grind)
        · rw [ite_eq_left rfl]
          exact lag_gain (Or.inr rfl) (by rw [ab_mul_nonneg (by decide +kernel), show ((2 : Nat) : Rat) = 2 from rfl]; grind)
      unfold firstOff
      rw [Rat.mul_comm (gain _)]; exact Rat.mul_le_mul_of_nonneg_left G p0

/-- what an error `e` in the nodes adds -/
theorem through2_near {f g : Nat → Nat → Rat} {e x z : Rat} {R : Nat} (hR : R = 1 ∨ R = 2) (h : ∀ j < 5, ∀ k < 5, ab (f j k - g j k) ≤ e) (hx : ab x ≤ R) (hz : ab z ≤ R) :
    ab (through2 f x z - through2 g x z) ≤ gain R * gain R * e := by
  have e0 := Rat.le_trans (ab_nonneg _) (h 0 (by omega) 0 (by omega))
  have a := lag_gain hR hx; have b := lag_gain hR hz
  have pos : ∀ t : Rat, 0 ≤ sum 5 fun k => ab (lag k t) := fun t => sum_nonneg fun _ _ => ab_nonneg _
  have c := mul_le (pos z) (Rat.le_trans (pos x) a) b a
  have c := Rat.mul_le_mul_of_nonneg_right c e0
  refine Rat.le_trans ?_ c
  unfold through2
  rw [← sum_sub, ← sum_prod, ← sum_mul_right]
  refine Rat.le_trans (ab_sum _ _) (sum_le fun j hj => ?_)
  rw [← sum_sub, ← sum_mul_right]
  refine Rat.le_trans (ab_sum _ _) (sum_le fun k hk => ?_)
  rw [show f j k * (lag k x * lag j z) - g j k * (lag k x * lag j z) = (lag j z * lag k x) * (f j k - g j k) by grind, ab_mul, ab_mul]
  exact Rat.mul_le_mul_of_nonneg_left (h j hj k hk) (Rat.mul_nonneg (ab_nonneg _) (ab_nonneg _))

/-! ## The value -/

section
-- places are up to `X`
variable (X : Rat)

/-- one step -/
def stepEst (y c : Est) : Est := ((y.mul (Est.just X)).round.plus c).round
def stepFits (y c : Est) : Bool := (y.mul (Est.just X)).fits && ((y.mul (Est.just X)).round.plus c).fits
def rowEst (c : Nat → Est) : Est := stepEst X (stepEst X (stepEst X (stepEst X (c 4) (c 3)) (c 2)) (c 1)) (c 0)
def rowFits (c : Nat → Est) : Bool := stepFits X (c 4) (c 3) && stepFits X (stepEst X (c 4) (c 3)) (c 2) && stepFits X (stepEst X (stepEst X (c 4) (c 3)) (c 2)) (c 1) &&
  stepFits X (stepEst X (stepEst X (stepEst X (c 4) (c 3)) (c 2)) (c 1)) (c 0)
def polyEst (c : Nat → Nat → Est) : Est :=
  let r := fun l => rowEst X (c l)
  stepEst X (stepEst X (stepEst X (stepEst X (stepEst X ⟨0, 0⟩ (r 4)) (r 3)) (r 2)) (r 1)) (r 0)
def polyFits (c : Nat → Nat → Est) : Bool :=
  let r := fun l => rowEst X (c l)
  rowFits X (c 0) && rowFits X (c 1) && rowFits X (c 2) && rowFits X (c 3) && rowFits X (c 4) && stepFits X ⟨0, 0⟩ (r 4) && stepFits X (stepEst X ⟨0, 0⟩ (r 4)) (r 3) &&
  stepFits X (stepEst X (stepEst X ⟨0, 0⟩ (r 4)) (r 3)) (r 2) && stepFits X (stepEst X (stepEst X (stepEst X ⟨0, 0⟩ (r 4)) (r 3)) (r 2)) (r 1) &&
  stepFits X (stepEst X (stepEst X (stepEst X (stepEst X ⟨0, 0⟩ (r 4)) (r 3)) (r 2)) (r 1)) (r 0)
end

theorem step_off {s t : Est} {X y Y x c C r : Rat} (hx : ab x ≤ X) (hy : s.Of y Y) (hc : t.Of c C) (hf : stepFits X s t = true) (h : step all y x c r) : (stepEst X s t).Of r (Y * x + C) := by
  obtain ⟨p, h1, h2⟩ := h
  unfold stepFits Est.fits at hf
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hf
  exact (((hy.mul (Est.Of.just hx)).wide h1 hf.1).plus hc).wide (Or.inr h2.near) hf.2

theorem row_off {e : Nat → Est} {c C : Nat → Rat} {X x r : Rat} (hx : ab x ≤ X) (hc : ∀ k < 5, (e k).Of (c k) (C k)) (hf : rowFits X e = true) (h : row all c x r) :
    (rowEst X e).Of r (sum 5 fun k => C k * power x k) := by
  obtain ⟨a, h1, b, h2, d, h3, h4⟩ := h
  unfold rowFits at hf
  simp only [Bool.and_eq_true] at hf
  have := step_off hx (step_off hx (step_off hx (step_off hx (hc 4 (by omega)) (hc 3 (by omega)) hf.1.1.1 h1) (hc 2 (by omega)) hf.1.1.2 h2) (hc 1 (by omega)) hf.1.2 h3) (hc 0 (by omega)) hf.2 h4
  rw [sum5]; simp only [power]
  rwa [show (((C 4 * x + C 3) * x + C 2) * x + C 1) * x + C 0 = C 0 * 1 + C 1 * (1 * x) + C 2 * (1 * x * x) + C 3 * (1 * x * x * x) + C 4 * (1 * x * x * x * x) by grind] at this

/-- **The value of the polynomial for a cell** -/
theorem poly_off {e : Nat → Nat → Est} {c C : Nat → Nat → Rat} {X x z r : Rat} (hx : ab x ≤ X) (hz : ab z ≤ X) (hc : ∀ l < 5, ∀ k < 5, (e l k).Of (c l k) (C l k)) (hf : polyFits X e = true)
    (h : poly all c x z r) : (polyEst X e).Of r (powers C x z) := by
  obtain ⟨y4, h1, r4, h2, y3, h3, r3, h4, y2, h5, r2, h6, y1, h7, r1, h8, y0, h9, h10⟩ := h
  unfold polyFits at hf
  simp only [Bool.and_eq_true] at hf
  have R : ∀ l (hl : l < 5) y, rowFits X (e l) = true → row all (c l) x y → (rowEst X (e l)).Of y (sum 5 fun k => C l k * power x k) := fun l hl y f h => row_off hx (hc l hl) f h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨f0, f1⟩, f2⟩, f3⟩, f4⟩, g4⟩, g3⟩, g2⟩, g1⟩, g0⟩ := hf
  have z0 : Est.Of ⟨0, 0⟩ 0 0 := ⟨by rw [ab_zero]; exact Rat.le_refl, by rw [show (0 : Rat) - 0 = 0 by grind, ab_zero]; exact Rat.le_refl⟩
  have := step_off hz (step_off hz (step_off hz (step_off hz (step_off hz z0 (R 4 (by omega) _ f4 h1) g4 h2) (R 3 (by omega) _ f3 h3) g3 h4) (R 2 (by omega) _ f2 h5) g2 h6) (R 1 (by omega) _ f1 h7) g1 h8)
    (R 0 (by omega) _ f0 h9) g0 h10
  unfold powers; rw [sum5]
  generalize (sum 5 fun k => C 0 k * power x k) = Y0 at *; generalize (sum 5 fun k => C 1 k * power x k) = Y1 at *; generalize (sum 5 fun k => C 2 k * power x k) = Y2 at *
  generalize (sum 5 fun k => C 3 k * power x k) = Y3 at *; generalize (sum 5 fun k => C 4 k * power x k) = Y4 at *
  simp only [power]
  rwa [show ((((0 * z + Y4) * z + Y3) * z + Y2) * z + Y1) * z + Y0 = Y0 * 1 + Y1 * (1 * z) + Y2 * (1 * z * z) + Y3 * (1 * z * z * z) + Y4 * (1 * z * z * z * z) by grind] at this

end MeasureProof
