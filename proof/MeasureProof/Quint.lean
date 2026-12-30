import MeasureProof.Block
import MeasureProof.Sums

/-! # The polynomial through 5 nodes, as it is calculated

`through5` in tile.c finds the coefficients of the polynomial through 5 nodes. `combo` are the sums in it, and `powers_through` says that they are the right
ones. When the nodes are close to a line, the coefficients are small (`Five.combo`), which keeps the rounding small (`through5_off`). -/

namespace MeasureProof

/-! ## The coefficients -/

/-- what node `j` counts in the sum for coefficient `l`, before that is divided -/
def share (l j : Nat) : Int :=
  match l with
  | 0 => match j with | 2 => 1 | _ => 0
  | 1 => match j with | 0 => 1 | 1 => -8 | 3 => 8 | 4 => -1 | _ => 0
  | 2 => match j with | 0 => -1 | 1 => 16 | 2 => -30 | 3 => 16 | 4 => -1 | _ => 0
  | 3 => match j with | 0 => -1 | 1 => 2 | 3 => -2 | 4 => 1 | _ => 0
  | 4 => match j with | 0 => 1 | 1 => -4 | 2 => 6 | 3 => -4 | 4 => 1 | _ => 0
  | _ => 0
def combo (l : Nat) (g : Nat → Rat) : Rat := sum 5 fun j => (share l j : Rat) * g j

/-- and what that is multiplied with. `q` is 4 divided by the distance of the nodes in cells -/
def part5 (q : Rat) (l : Nat) : Rat := match l with | 0 => 1 | 1 => q / 12 | 2 => q * q / 24 | 3 => q * q * q / 12 | 4 => q * q * q * q / 24 | _ => 0

/-- powers of a number -/
def power (x : Rat) : Nat → Rat | 0 => 1 | n + 1 => power x n * x

theorem combo_0 (g : Nat → Rat) : combo 0 g = g 2 := by unfold combo; rw [sum5]; show ((0 : Int) : Rat) * g 0 + ((0 : Int) : Rat) * g 1 + ((1 : Int) : Rat) * g 2 + ((0 : Int) : Rat) * g 3 + ((0 : Int) : Rat) * g 4 = _; push_cast; grind
theorem combo_1 (g : Nat → Rat) : combo 1 g = 8 * (g 3 - g 1) - (g 4 - g 0) := by
  unfold combo; rw [sum5]; show ((1 : Int) : Rat) * g 0 + ((-8 : Int) : Rat) * g 1 + ((0 : Int) : Rat) * g 2 + ((8 : Int) : Rat) * g 3 + ((-1 : Int) : Rat) * g 4 = _; push_cast; grind
theorem combo_2 (g : Nat → Rat) : combo 2 g = 16 * (g 1 + g 3) - (g 0 + g 4) - 30 * g 2 := by
  unfold combo; rw [sum5]; show ((-1 : Int) : Rat) * g 0 + ((16 : Int) : Rat) * g 1 + ((-30 : Int) : Rat) * g 2 + ((16 : Int) : Rat) * g 3 + ((-1 : Int) : Rat) * g 4 = _; push_cast; grind
theorem combo_3 (g : Nat → Rat) : combo 3 g = g 4 - g 0 - 2 * (g 3 - g 1) := by
  unfold combo; rw [sum5]; show ((-1 : Int) : Rat) * g 0 + ((2 : Int) : Rat) * g 1 + ((0 : Int) : Rat) * g 2 + ((-2 : Int) : Rat) * g 3 + ((1 : Int) : Rat) * g 4 = _; push_cast; grind
theorem combo_4 (g : Nat → Rat) : combo 4 g = g 0 + g 4 - 4 * (g 1 + g 3) + 6 * g 2 := by
  unfold combo; rw [sum5]; show ((1 : Int) : Rat) * g 0 + ((-4 : Int) : Rat) * g 1 + ((6 : Int) : Rat) * g 2 + ((-4 : Int) : Rat) * g 3 + ((1 : Int) : Rat) * g 4 = _; push_cast; grind

/-- the five numbers from 0 to 4 -/
theorem five_cases {l : Nat} (h : l < 5) : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 := by omega

/-- **The polynomial with these coefficients is the one through the nodes** -/
theorem powers_through (g : Nat → Rat) (q x : Rat) : (sum 5 fun l => combo l g * part5 q l * power x l) = sum 5 fun k => g k * lag k (q * x) := by
  rw [sum5, sum5, combo_0, combo_1, combo_2, combo_3, combo_4]
  have e : power x 0 = 1 ∧ power x 1 = x ∧ power x 2 = x * x ∧ power x 3 = x * x * x ∧ power x 4 = x * x * x * x := by
    refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;> simp only [power] <;> grind
  rw [e.1, e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2]
  unfold part5 lag
  grind

theorem combo_add (l : Nat) (f g : Nat → Rat) : combo l (fun j => f j + g j) = combo l f + combo l g := by
  unfold combo; rw [← sum_add]; exact sum_congr fun j _ => by grind
theorem combo_mul (l : Nat) (g : Nat → Rat) (c : Rat) : combo l (fun j => g j * c) = combo l g * c := by
  unfold combo; rw [← sum_mul_right]; exact sum_congr fun j _ => by grind
/-- first along one direction, then along the other one -/
theorem combo_comm (k l : Nat) (g : Nat → Nat → Rat) : combo l (fun j => combo k (g j)) = combo k fun p => combo l fun j => g j p := by
  unfold combo
  simp only [← sum_mul]
  rw [sum_comm]
  exact sum_congr fun p _ => sum_congr fun j _ => by grind

/-! ## How large they are -/

/-- the most a sum can be for nodes up to 1 -/
def weigh (l : Nat) : Rat := match l with | 0 => 1 | 1 => 18 | 2 => 64 | 3 => 6 | 4 => 16 | _ => 0

/-- 5 nodes in a row: they are at most `s`, two next to each other differ by at most `A`, and `B` is for how much they bend -/
structure Five (g : Nat → Rat) (s A B : Rat) : Prop where
  most : ∀ k < 5, ab (g k) ≤ s
  slope : ∀ k < 4, ab (g (k + 1) - g k) ≤ A
  bend : ∀ k < 3, ab (g k - 2 * g (k + 1) + g (k + 2)) ≤ B

def comboMost (s A B : Rat) (l : Nat) : Rat := match l with | 0 => s | 1 => min (18 * s) (16 * A) | 2 => min (64 * s) (16 * B) | 3 => min (6 * s) (2 * B) | 4 => min (16 * s) (4 * B) | _ => 0

theorem combo_weigh {g : Nat → Rat} {s : Rat} (h : ∀ k < 5, ab (g k) ≤ s) {l : Nat} (hl : l < 5) : ab (combo l g) ≤ weigh l * s := by
  have h0 := ab_le.1 (h 0 (by omega)); have h1 := ab_le.1 (h 1 (by omega)); have h2 := ab_le.1 (h 2 (by omega)); have h3 := ab_le.1 (h 3 (by omega)); have h4 := ab_le.1 (h 4 (by omega))
  rw [ab_le]
  rcases five_cases hl with rfl | rfl | rfl | rfl | rfl
  · rw [combo_0]; unfold weigh; constructor <;> grind
  · rw [combo_1]; unfold weigh; constructor <;> grind
  · rw [combo_2]; unfold weigh; constructor <;> grind
  · rw [combo_3]; unfold weigh; constructor <;> grind
  · rw [combo_4]; unfold weigh; constructor <;> grind

theorem Five.combo {g : Nat → Rat} {s A B : Rat} (h : Five g s A B) {l : Nat} (hl : l < 5) : ab (combo l g) ≤ comboMost s A B l := by
  have w := combo_weigh h.most hl
  have a0 := ab_le.1 (h.slope 0 (by omega)); have a1 := ab_le.1 (h.slope 1 (by omega)); have a2 := ab_le.1 (h.slope 2 (by omega)); have a3 := ab_le.1 (h.slope 3 (by omega))
  have b0 := ab_le.1 (h.bend 0 (by omega)); have b1 := ab_le.1 (h.bend 1 (by omega)); have b2 := ab_le.1 (h.bend 2 (by omega))
  simp only [Nat.zero_add, Nat.reduceAdd] at a0 a1 a2 a3 b0 b1 b2
  have two : ∀ {x p r : Rat}, ab x ≤ p → ab x ≤ r → ab x ≤ min p r := fun {x p r} h1 h2 => by rcases min_cases p r with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> assumption
  rcases five_cases hl with rfl | rfl | rfl | rfl | rfl
  · unfold weigh at w; unfold comboMost; grind
  · exact two w (by rw [ab_le, combo_1]; constructor <;> grind)
  · exact two w (by rw [ab_le, combo_2]; constructor <;> grind)
  · exact two w (by rw [ab_le, combo_3]; constructor <;> grind)
  · exact two w (by rw [ab_le, combo_4]; constructor <;> grind)

theorem weigh_pos (l : Nat) : 0 ≤ weigh l := by unfold weigh; split <;> decide +kernel

/-! ## Between the nodes -/

/-- the polynomials of the nodes, `p` is how far the place is from the first node -/
def Pe.lagP (p : Pe) : List Pe :=
  let b := p.sub Pe.one; let a := b.sub Pe.one; let c := a.sub Pe.one; let d := c.sub Pe.one
  [((b.mul a).mul (c.mul d)).mul (.num 1 0 24), ((p.mul a).mul (c.mul d)).mul (.num 1 0 6), ((p.mul b).mul (c.mul d)).mul (.num 1 0 4),
   ((p.mul b).mul (a.mul d)).mul (.num 1 0 6), ((p.mul b).mul (a.mul c)).mul (.num 1 0 24)]
theorem lag_near : Pe.small 64 64 7 5 14 7 0 (Pe.lagP (Pe.x.add Pe.one)) = true := by decide +kernel
theorem lag_far : Pe.small 64 64 221 100 14 8 0 (Pe.lagP Pe.x) = true := by decide +kernel

/-- how much the interpolation can make an error in the nodes larger, up to `R` nodes from the middle one -/
def gain (R : Nat) : Rat := if R = 1 then 7 / 5 else 221 / 100

theorem lagP_total (p : Pe) (x y : Rat) (h : p.val x y = t + 2) : Pe.total (Pe.lagP p) x y = sum 5 fun k => ab (lag k t) := by
  have n : ∀ d : Nat, (((1 : Nat) : Rat) - (0 : Nat)) / (d : Nat) = 1 / d := fun d => by rw [show ((1 : Nat) : Rat) - (0 : Nat) = 1 by decide +kernel]
  rw [sum5]
  simp only [Pe.lagP, Pe.total, Pe.val, Pe.val_one, h, n, Rat.add_zero]
  have e24 : ((24 : Nat) : Rat) = 24 := rfl; have e6 : ((6 : Nat) : Rat) = 6 := rfl; have e4 : ((4 : Nat) : Rat) = 4 := rfl
  rw [e24, e6, e4, show (t + 2 - 1) * (t + 2 - 1 - 1) * ((t + 2 - 1 - 1 - 1) * (t + 2 - 1 - 1 - 1 - 1)) * (1 / 24) = lag 0 t by unfold lag; grind,
    show (t + 2) * (t + 2 - 1 - 1) * ((t + 2 - 1 - 1 - 1) * (t + 2 - 1 - 1 - 1 - 1)) * (1 / 6) = -lag 1 t by unfold lag; grind,
    show (t + 2) * (t + 2 - 1) * ((t + 2 - 1 - 1 - 1) * (t + 2 - 1 - 1 - 1 - 1)) * (1 / 4) = lag 2 t by unfold lag; grind,
    show (t + 2) * (t + 2 - 1) * ((t + 2 - 1 - 1) * (t + 2 - 1 - 1 - 1 - 1)) * (1 / 6) = -lag 3 t by unfold lag; grind,
    show (t + 2) * (t + 2 - 1) * ((t + 2 - 1 - 1) * (t + 2 - 1 - 1 - 1)) * (1 / 24) = lag 4 t by unfold lag; grind, ab_neg, ab_neg]
  grind

theorem lag_gain {R : Nat} (hR : R = 1 ∨ R = 2) {t : Rat} (h : ab t ≤ R) : (sum 5 fun k => ab (lag k t)) ≤ gain R := by
  have b := ab_le.1 h
  have e1 : ((2 ^ 0 : Nat) : Rat) = 1 := rfl
  have e64 : ((64 : Nat) : Rat) = 64 := rfl
  rcases hR with rfl | rfl
  · have c : ((1 : Nat) : Rat) = 1 := rfl
    have e7 : ((2 ^ 7 : Nat) : Rat) = 128 := by decide +kernel
    rw [c] at b
    rw [← lagP_total (Pe.x.add Pe.one) (t + 1) 0 (by simp only [Pe.val, Pe.val_one]; grind)]
    exact Pe.small_spec lag_near (by grind) (by rw [e64, e7]; grind) Rat.le_refl (by rw [e1]; grind)
  · have c : ((2 : Nat) : Rat) = 2 := rfl
    have e8 : ((2 ^ 8 : Nat) : Rat) = 256 := by decide +kernel
    rw [c] at b
    rw [← lagP_total Pe.x (t + 2) 0 rfl]
    exact Pe.small_spec lag_far (by grind) (by rw [e64, e8]; grind) Rat.le_refl (by rw [e1]; grind)

/-! ## Rounding -/

section
variable {m : Type → Type} [Monad m] (A : Arith m)

def fiveOf (a b c d e : Rat) (l : Nat) : Rat := match l with | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | _ => 0

/-- `through5` for one block -/
def through5 (q : Rat) (g : Nat → Rat) : m (Nat → Rat) := do
  let d1 ← A.sub (g 3) (g 1)
  let d2 ← A.sub (g 4) (g 0)
  let s1 ← A.add (g 1) (g 3)
  let s2 ← A.add (g 0) (g 4)
  let c1 ← A.mul (← A.sub (← A.twice 3 d1) d2) (← A.float (q / 12))
  let c2 ← A.mul (← A.sub (← A.sub (← A.twice 4 s1) s2) (← A.mul 30 (g 2))) (← A.float (q * q / 24))
  let c3 ← A.mul (← A.sub d2 (← A.twice 1 d1)) (← A.float (q * q * q / 12))
  let c4 ← A.mul (← A.add (← A.sub s2 (← A.twice 2 s1)) (← A.mul 6 (g 2))) (← A.float (q * q * q * q / 24))
  return fiveOf (g 2) c1 c2 c3 c4
end

/-- a difference before it is rounded -/
theorem Est.Of.minus {s t : Est} {x X y Y : Rat} (h : s.Of x X) (k : t.Of y Y) : (s.plus t).Of (x - y) (X - Y) := by
  refine ⟨?_, ?_⟩ <;> unfold Est.plus <;> dsimp only
  · have := ab_sub X Y; have := h.most; have := k.most; grind
  · have := ab_sub (x - X) (y - Y); have := h.off; have := k.off; rw [show x - y - (X - Y) = x - X - (y - Y) by grind]; grind
/-- when something better is known about the most it can be -/
def Est.tight (s : Est) (m : Rat) : Est := ⟨m, s.e⟩
theorem Est.Of.tight {s : Est} {x X m : Rat} (h : s.Of x X) (hm : ab X ≤ m) : (s.tight m).Of x X := ⟨hm, h.off⟩
def Est.mul (s t : Est) : Est := ⟨s.m * t.m, s.m * t.e + s.e * (t.m + t.e)⟩
theorem Est.Of.mul {s t : Est} {x X y Y : Rat} (h : s.Of x X) (k : t.Of y Y) : (s.mul t).Of (x * y) (X * Y) := by
  refine ⟨ab_mul_le h.most k.most, ?_⟩
  have a := ab_mul_le h.off k.abs; have b := ab_mul_le h.most k.off
  have := ab_add ((x - X) * y) (X * (y - Y)); rw [show (x - X) * y + X * (y - Y) = x * y - X * Y by grind] at this
  unfold Est.mul; dsimp only; grind
/-- an exact number -/
def Est.just (m : Rat) : Est := ⟨m, 0⟩
theorem Est.Of.just {x m : Rat} (h : ab x ≤ m) : (Est.just m).Of x x := ⟨h, by rw [show x - x = 0 by grind, ab_zero]; exact Rat.le_refl⟩

/-- the calculation of the bound: `s` is the most for a node, `d1` and `d2` for the first two differences, and `b` for the sums. `coPre` is a sum in the
brackets before it is rounded, and `coMid` the part of it that is rounded before the last sum -/
def coMid (s : Rat) (l : Nat) : Est :=
  let t := (Est.just (2 * s)).round
  match l with
  | 2 => ((t.times 16).plus t).tight (34 * s)
  | 4 => (t.plus (t.times 4)).tight (10 * s)
  | _ => ⟨0, 0⟩
def coPre (s d1 d2 : Rat) (b : Nat → Rat) (l : Nat) : Est :=
  let r := fun x => (Est.just x).round
  (match l with
    | 1 => ((r d1).times 8).plus (r d2)
    | 2 => (coMid s 2).round.plus (r (30 * s))
    | 3 => (r d2).plus ((r d1).times 2)
    | 4 => (coMid s 4).round.plus (r (6 * s))
    | _ => ⟨0, 0⟩).tight (b l)
def coEst (q s d1 d2 : Rat) (b : Nat → Rat) (l : Nat) : Est := if l = 0 then ⟨b 0, 0⟩ else ((coPre s d1 d2 b l).round.mul (Est.just (part5 q l)).round).round

def Est.fits (s : Est) : Bool := decide (s.m + s.e ≤ 4294967296)
/-- no number is over 2^32 -/
def coFits (q s d1 d2 : Rat) (b : Nat → Rat) : Bool :=
  (Est.just d1).fits && (Est.just d2).fits && (Est.just (2 * s)).fits && (Est.just (30 * s)).fits && (Est.just (6 * s)).fits && (coMid s 2).fits && (coMid s 4).fits &&
  [1, 2, 3, 4].all fun l => (coPre s d1 d2 b l).fits && ((coPre s d1 d2 b l).round.mul (Est.just (part5 q l)).round).fits

/-- **The rounding of the coefficients** -/
theorem through5_off {q s d1 d2 : Rat} {b : Nat → Rat} {g c : Nat → Rat} (hq : q = 1 / 2 ∨ q = 1) (hs : ∀ k < 5, ab (g k) ≤ s) (h1 : ab (g 3 - g 1) ≤ d1) (h2 : ab (g 4 - g 0) ≤ d2)
    (hb : ∀ l < 5, ab (combo l g) ≤ b l) (hf : coFits q s d1 d2 b = true) (h : through5 all q g c) :
    ∀ l < 5, (coEst q s d1 d2 b l).Of (c l) (combo l g * part5 q l) := by
  obtain ⟨a1, i1, a2, i2, t1, i3, t2, i4, w1, i5, x1, i6, p1, i7, c1, i8, w2, i9, x2, i10, w3, i11, x3, i12, p2, i13, c2, i14, w4, i15, x4, i16, p3, i17, c3, i18, w5, i19, x5, i20, w6, i21, x6, i22,
    p4, i23, c4, i24, rfl⟩ := h
  unfold coFits at hf
  simp only [Bool.and_eq_true, List.all_cons, List.all_nil, Est.fits, decide_eq_true_eq] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨f1, f2⟩, f3⟩, f4⟩, f5⟩, f6⟩, f7⟩, ⟨f8, f9⟩, ⟨f10, f11⟩, ⟨f12, f13⟩, ⟨f14, f15⟩, _⟩ := hf
  have two : ∀ {i j : Nat}, i < 5 → j < 5 → ab (g i + g j) ≤ 2 * s := fun {i j} hi hj => by have := ab_add (g i) (g j); have := hs _ hi; have := hs _ hj; grind
  have part : ∀ l, ab (part5 q l) ≤ part5 q l := by
    intro l
    have : 0 ≤ part5 q l := by unfold part5; rcases hq with rfl | rfl <;> split <;> decide +kernel
    rw [ab_of_nonneg this]; exact Rat.le_refl
  have small : ∀ l, (Est.just (part5 q l)).m + (Est.just (part5 q l)).e ≤ 4294967296 := by
    intro l; unfold Est.just part5; dsimp only
    rcases hq with rfl | rfl <;> split <;> decide +kernel
  have A1 := (Est.Of.just h1).wide (Or.inr i1) f1; have A2 := (Est.Of.just h2).wide (Or.inr i2) f2
  have T1 := (Est.Of.just (two (i := 1) (j := 3) (by omega) (by omega))).wide (Or.inr i3.near) f3; have T2 := (Est.Of.just (two (i := 0) (j := 4) (by omega) (by omega))).wide (Or.inr i4.near) f3
  have e8 : ((2 ^ 3 : Nat) : Rat) = 8 := rfl; have e16 : ((2 ^ 4 : Nat) : Rat) = 16 := rfl; have e2 : ((2 ^ 1 : Nat) : Rat) = 2 := rfl; have e4 : ((2 ^ 2 : Nat) : Rat) = 4 := rfl
  have i5 : w1 = _ := i5; have i9 : w2 = _ := i9; have i15 : w4 = _ := i15; have i19 : w5 = _ := i19
  rw [e8] at i5; rw [e16] at i9; rw [e2] at i15; rw [e4] at i19
  subst i5 i9 i15 i19
  have h2s := hs 2 (by omega)
  intro l hl
  rcases five_cases hl with rfl | rfl | rfl | rfl | rfl
  · refine ⟨?_, ?_⟩
    · show ab (combo 0 g * 1) ≤ b 0; rw [Rat.mul_one]; exact hb 0 hl
    · show ab (g 2 - combo 0 g * 1) ≤ 0; rw [combo_0, show g 2 - g 2 * 1 = 0 by grind, ab_zero]; exact Rat.le_refl
  · have x := ((A1.times 8).minus A2).tight (m := b 1) (by rw [← combo_1]; exact hb 1 hl)
    rw [← combo_1] at x
    exact ((x.wide (Or.inr i6) f8).mul ((Est.Of.just (part 1)).wide (Or.inr i7.1) (small 1))).wide i8 f9
  · have x := ((T1.times 16).minus T2).tight (m := 34 * s) (by
      have := ab_sub (16 * (g 1 + g 3)) (g 0 + g 4); have := ab_mul_nonneg (x := 16) (y := g 1 + g 3) (by decide +kernel)
      have := two (i := 1) (j := 3) (by omega) (by omega); have := two (i := 0) (j := 4) (by omega) (by omega); grind)
    have y := (Est.Of.just (x := 30 * g 2) (m := 30 * s) (by rw [ab_mul_nonneg (by decide +kernel)]; grind)).wide i11 f4
    have z := ((x.wide (Or.inr i10) f6).minus y).tight (m := b 2) (by rw [← combo_2]; exact hb 2 hl)
    rw [← combo_2] at z
    exact ((z.wide (Or.inr i12) f10).mul ((Est.Of.just (part 2)).wide (Or.inr i13.1) (small 2))).wide i14 f11
  · have x := (A2.minus (A1.times 2)).tight (m := b 3) (by rw [← combo_3]; exact hb 3 hl)
    rw [← combo_3] at x
    exact ((x.wide (Or.inr i16) f12).mul ((Est.Of.just (part 3)).wide (Or.inr i17.1) (small 3))).wide i18 f13
  · have x := (T2.minus (T1.times 4)).tight (m := 10 * s) (by
      have := ab_sub (g 0 + g 4) (4 * (g 1 + g 3)); have := ab_mul_nonneg (x := 4) (y := g 1 + g 3) (by decide +kernel)
      have := two (i := 1) (j := 3) (by omega) (by omega); have := two (i := 0) (j := 4) (by omega) (by omega); grind)
    have y := (Est.Of.just (x := 6 * g 2) (m := 6 * s) (by rw [ab_mul_nonneg (by decide +kernel)]; grind)).wide i21 f5
    have z := ((x.wide (Or.inr i20) f7).plus y).tight (m := b 4) (by rw [← combo_4]; exact hb 4 hl)
    rw [← combo_4] at z
    exact ((z.wide (Or.inr i22.near) f14).mul ((Est.Of.just (part 4)).wide (Or.inr i23.1) (small 4))).wide i24 f15

end MeasureProof
