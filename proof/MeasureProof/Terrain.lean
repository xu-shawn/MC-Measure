import MeasureProof.Spline
import MeasureProof.Mix
import MeasureProof.Floats

/-! # The terrain in cubiomes

`getSpline` is `getSplinef` from lib/biomenoise.c, with the numbers that it really has (`Tables.splines`). It is a spline over continentalness, of
splines over erosion, of splines over the ridges.

`between_off` says how much the rounding changes between two points. For those over the ridges `pieceOf` also finds the polynomials that they are made of. -/

namespace MeasureProof

/-- a number of Land.lean -/
def bin (x : Int × Nat) : Rat := x.1 / (2 ^ x.2 : Nat)

/-- what is at a point of a spline: a number, or another spline -/
inductive Kid where
  | num (v : Rat)
  | sub (i : Nat)
deriving DecidableEq

structure Knot where
  loc : Rat
  der : Rat
  val : Kid

/-- `Spline`: `typ`, and the points -/
def stack (i : Nat) : Nat × List Knot :=
  let s := Tables.splines.getD i (0, [])
  (s.1, s.2.map fun p => ⟨bin p.1, bin p.2.1, if p.2.2.1 = 0 then .num (bin p.2.2.2) else .sub p.2.2.2.1.toNat⟩)

section
variable {m : Type → Type} [Monad m] (A : Arith m)

/-- the last part of `getSplinef`, between two points where it is `a` and `b` -/
def between (p q : Knot) (f a b : Rat) : m Rat := do
  let w ← A.sub q.loc p.loc
  let k ← A.div (← A.sub f p.loc) w
  let x ← A.sub (← A.mul p.der w) (← A.sub b a)
  let y ← A.add (← A.mul (-q.der) w) (← A.sub b a)
  A.add (← mixf A k a b) (← A.mul (← A.mul k (← A.sub 1 k)) (← mixf A k x y))

/-- the loop that looks for these two. The first point of the list is `i - 1` -/
def seek (val : Kid → m Rat) (f : Rat) : List Knot → m Rat
  | p :: q :: l => if l ≠ [] ∧ q.loc ≤ f then seek val f (q :: l) else do
    let a ← val p.val
    let b ← val q.val
    between A p q f a b
  | _ => return 0

/-- before the first point and after the last one -/
def beyond (val : Kid → m Rat) (f : Rat) (p : Knot) : m Rat := do
  let v ← val p.val
  if p.der = 0 then return v else A.add v (← A.mul p.der (← A.sub f p.loc))

/-- one spline, `val` calculates what is at its points -/
def tier (val : Kid → m Rat) (f : Rat) : List Knot → m Rat
  | [] => return 0
  | p :: l =>
    let z := l.getLastD p
    if f ≤ p.loc ∨ z.loc ≤ f then beyond A val f (if f ≤ p.loc then p else z) else seek A val f (p :: l)

/-- `getSplinef`. The splines are not deeper than 4 -/
def getSpline (vals : Nat → Rat) : Nat → Kid → m Rat
  | _, .num v => return v
  | 0, .sub _ => return 0
  | n + 1, .sub i => tier A (getSpline vals n) (vals (stack i).1) (stack i).2
end

theorem le_max1 (x y : Rat) : x ≤ max x y := by show x ≤ if x ≤ y then y else x; split <;> grind
theorem le_max2 (x y : Rat) : y ≤ max x y := by show y ≤ if x ≤ y then y else x; split <;> grind

/-! ## Rounding -/

/-- the same without rounding -/
def hermite (p q : Knot) (f a b : Rat) : Rat :=
  let w := q.loc - p.loc
  let k := (f - p.loc) / w
  a + k * (b - a) + k * (1 - k) * (p.der * w - (b - a) + k * (-q.der * w + (b - a) - (p.der * w - (b - a))))

/-- a number that can be off because of `w`, divided by `w`: `d` is how far both are off -/
def partErr (w : Rat) : Rat := 2 * (u * w + speck) / (w - (u * w + speck))

theorem div_off {x X y w d : Rat} (h0 : 0 ≤ X) (h1 : X ≤ w) (hd : d < w) (hx : ab (x - X) ≤ d) (hy : ab (y - w) ≤ d) : ab (x / y - X / w) ≤ 2 * d / (w - d) := by
  have d0 : 0 ≤ d := Rat.le_trans (ab_nonneg _) hx
  have w0 : 0 < w := by grind
  have hy' := ab_le.1 hy
  have y0 : 0 < y := by grind
  have z0 : 0 < w - d := by grind
  have e : x / y - X / w = ((x - X) * w + X * (w - y)) / (y * w) := by
    have a : x / y * y = x := Rat.div_mul_cancel (by grind)
    have b : X / w * w = X := Rat.div_mul_cancel (by grind)
    have c : ((x - X) * w + X * (w - y)) / (y * w) * (y * w) = (x - X) * w + X * (w - y) := Rat.div_mul_cancel (by have := Rat.mul_pos y0 w0; grind)
    refine Rat.le_antisymm ?_ ?_ <;> refine Rat.le_of_mul_le_mul_right (c := y * w) ?_ (Rat.mul_pos y0 w0) <;> rw [c] <;>
      generalize x / y = s at * <;> generalize X / w = t at * <;> subst a <;> subst b <;> grind
  have n : ab ((x - X) * w + X * (w - y)) ≤ 2 * d * w := by
    have a := ab_mul_le hx (show ab w ≤ w by rw [ab_of_nonneg (by grind)]; exact Rat.le_refl)
    have b := ab_mul_le (show ab X ≤ w by rw [ab_of_nonneg h0]; exact h1) (show ab (w - y) ≤ d by rw [ab_sub_comm]; exact hy)
    have := ab_add ((x - X) * w) (X * (w - y)); grind
  rw [e]
  have c : ((x - X) * w + X * (w - y)) / (y * w) * (y * w) = (x - X) * w + X * (w - y) := Rat.div_mul_cancel (by have := Rat.mul_pos y0 w0; grind)
  have c2 : 2 * d / (w - d) * (w - d) = 2 * d := Rat.div_mul_cancel (by grind)
  refine Rat.le_of_mul_le_mul_right (c := y * w) ?_ (Rat.mul_pos y0 w0)
  have g : ab (((x - X) * w + X * (w - y)) / (y * w)) * (y * w) = ab ((x - X) * w + X * (w - y)) := by
    have : ab (y * w) = y * w := ab_of_nonneg (Rat.le_of_lt (Rat.mul_pos y0 w0))
    rw [← this, ← ab_mul, this, c]
  rw [g]
  have r0 : 0 ≤ 2 * d / (w - d) := by rw [Rat.div_def]; exact Rat.mul_nonneg (by grind) (Rat.le_of_lt (Rat.inv_pos.2 z0))
  have := Rat.mul_le_mul_of_nonneg_left (show (w - d) * w ≤ y * w from Rat.mul_le_mul_of_nonneg_right (by grind) (Rat.le_of_lt w0)) r0
  rw [← Rat.mul_assoc, c2] at this
  exact Rat.le_trans n this

/-- the bound for `between`: `w` between the points, `M` the most at both, `D` the most between them, `d0` and `d1` the slopes. The parts of it are
`k`, `1 - k`, `b - a`, the two ends of the second `mixf`, and both `mixf` before the last addition -/
def Est.capped (s : Est) (m : Rat) : Est := (s.round).tight m
structure BetweenEst where
  k : Est
  l : Est
  d : Est
  x : Est
  y : Est
  s : Est
  t : Est
  r : Est
def betweenEst (w M D d0 d1 : Rat) : BetweenEst :=
  let W : Est := (Est.just w).round
  let k := (Est.mk 1 (partErr w)).round
  let l := ((Est.just 1).plus k).capped 1
  let d := (Est.just D).round
  let x := ((W.times d0).round.plus d).round
  let y := ((W.times (-d1)).round.plus d).round
  let s := ((Est.just M).plus (k.mul d).round).capped M
  let g := (y.plus x).round
  let t := (x.plus (k.mul g).round).capped (x.m + y.m)
  let q := (k.mul l).capped (1 / 4)
  ⟨k, l, d, x, y, s, t, (s.plus (q.mul t).round).round⟩
/-- nothing in it is over 2^32 -/
def betweenFits (w M D d0 d1 : Rat) : Bool :=
  let W : Est := (Est.just w).round
  let b := betweenEst w M D d0 d1
  let g := (b.y.plus b.x).round
  let q := (b.k.mul b.l).capped (1 / 4)
  decide (0 < w) && decide (u * w + speck < w) && (Est.just w).fits && (Est.mk 1 (partErr w)).fits && ((Est.just 1).plus b.k).fits && (Est.just D).fits && (W.times d0).fits && ((W.times d0).round.plus b.d).fits &&
    (W.times (-d1)).fits && ((W.times (-d1)).round.plus b.d).fits && (b.k.mul b.d).fits && ((Est.just M).plus (b.k.mul b.d).round).fits && (b.y.plus b.x).fits &&
    (b.k.mul g).fits && (b.x.plus (b.k.mul g).round).fits && (b.k.mul b.l).fits && (q.mul b.t).fits && (b.s.plus (q.mul b.t).round).fits

theorem fit_le {s : Est} (h : s.fits = true) : s.m + s.e ≤ 4294967296 := of_decide_eq_true h

theorem share_range {f p q : Rat} (h0 : p ≤ f) (h1 : f ≤ q) (h : p < q) : 0 ≤ (f - p) / (q - p) ∧ (f - p) / (q - p) ≤ 1 := by
  have c : (f - p) / (q - p) * (q - p) = f - p := Rat.div_mul_cancel (by grind)
  exact ⟨by rw [Rat.div_def]; exact Rat.mul_nonneg (by grind) (Rat.le_of_lt (Rat.inv_pos.2 (by grind))), Rat.le_of_mul_le_mul_right (by rw [c]; grind) (show 0 < q - p by grind)⟩

theorem more_right {a b : Rat} (h : 0 ≤ b) : a ≤ a + b := by grind
theorem more_left {a b : Rat} (h : 0 ≤ b) : a ≤ b + a := by grind

/-- **The rounding between two points** -/
theorem between_off {p q : Knot} {f a b M D r : Rat} (h0 : p.loc ≤ f) (h1 : f ≤ q.loc) (ha : ab a ≤ M) (hb : ab b ≤ M) (hD : ab (b - a) ≤ D)
    (hf : betweenFits (q.loc - p.loc) M D p.der q.der = true) (h : between all p q f a b r) : (betweenEst (q.loc - p.loc) M D p.der q.der).r.Of r (hermite p q f a b) := by
  obtain ⟨w, hw, x1, hx1, k, hk, pd, hpd, d1, hd1, x, hx, qd, hqd, d2, hd2, y, hy, s, ⟨d3, hd3, m3, hm3, hs⟩, l, hl, kl, hkl, t, ⟨g, hg, m4, hm4, ht⟩, z, hz, hr⟩ := h
  unfold betweenFits at hf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨f0, f1⟩, f2⟩, f3⟩, f4⟩, f5⟩, f6⟩, f7⟩, f8⟩, f9⟩, f10⟩, f11⟩, f12⟩, f13⟩, f14⟩, f15⟩, f16⟩, f17⟩ := hf
  unfold hermite betweenEst at *
  dsimp only at *
  change Rounds _ _ at hw hx1 hk hd1 hd2 hd3 hl hg hx
  generalize hw' : q.loc - p.loc = w' at *
  have r := share_range h0 h1 (show p.loc < q.loc by grind)
  rw [hw'] at r
  have ew : (Est.just w').round.Of w w' := (Est.Of.just (by rw [ab_of_nonneg (Rat.le_of_lt f0)]; exact Rat.le_refl)).wide (Or.inr hw) (fit_le f2)
  have small : ab (f - p.loc) ≤ w' := by rw [ab_of_nonneg (by grind)]; grind
  have wB : w' ≤ 4294967296 := by have := fit_le f2; unfold Est.just at this; dsimp only at this; grind
  have ex : ab (x1 - (f - p.loc)) ≤ u * w' + speck := by
    have := near_of_exact (Or.inr hx1) (Rat.le_trans small wB); have := Rat.mul_le_mul_of_nonneg_left small (Rat.le_of_lt u_pos); grind
  have ew2 : ab (w - w') ≤ u * w' + speck := by have := ew.off; unfold Est.round Est.just at this; dsimp only at this; grind
  have ek := (⟨by rw [ab_of_nonneg r.1]; exact r.2, div_off (by grind) (by grind) f1 ex ew2⟩ : (Est.mk 1 (partErr w')).Of _ _).wide (Or.inr hk) (fit_le f3)
  generalize (f - p.loc) / w' = K at *
  have ed := fun {r} (h : Rounds (b - a) r) => (Est.Of.just hD).wide (Or.inr h) (fit_le f5)
  have el := (((Est.Of.just (show ab (1 : Rat) ≤ 1 by decide)).minus ek).wide (Or.inr hl) (fit_le f4)).tight (m := 1) (by rw [ab_le]; constructor <;> grind)
  have eX := (((ew.times p.der).wide hpd (fit_le f6)).minus (ed hd1)).wide (Or.inr hx) (fit_le f7)
  have eY := (((ew.times (-q.der)).wide hqd (fit_le f8)).plus (ed hd2)).wide (Or.inr hy.1) (fit_le f9)
  have eS := (((Est.Of.just ha).plus ((ek.mul (ed hd3)).wide hm3 (fit_le f10))).wide (Or.inr hs.1) (fit_le f11)).tight (m := M) (by
    have := ab_mix_le r.1 r.2 ha hb; rwa [show (1 - K) * a + K * b = a + K * (b - a) by grind] at this)
  have eG := (eY.minus eX).wide (Or.inr hg) (fit_le f12)
  have eT := ((eX.plus ((ek.mul eG).wide hm4 (fit_le f13))).wide (Or.inr ht.1) (fit_le f14)).tight (by
    have h1 := eX.most; have h2 := eY.most; have h3 := eX.m0; have h4 := eY.m0
    have := ab_mix_le r.1 r.2 (Rat.le_trans h1 (more_right h4)) (Rat.le_trans h2 (more_left h3))
    rwa [show ∀ X Y : Rat, (1 - K) * X + K * Y = X + K * (Y - X) from fun X Y => by grind] at this)
  have eQ := ((ek.mul el).wide hkl (fit_le f15)).tight (m := 1 / 4) (by
    have := sq_nonneg (K - 1 / 2); have := Rat.mul_nonneg r.1 (show 0 ≤ 1 - K by grind); rw [ab_le]; constructor <;> grind)
  exact (eS.plus ((eQ.mul eT).wide hz (fit_le f16))).wide (Or.inr hr.1) (fit_le f17)

/-- other values at the points change it at most as much -/
theorem hermite_conv {p q : Knot} {f a b a' b' e : Rat} (h0 : p.loc ≤ f) (h1 : f ≤ q.loc) (h : p.loc < q.loc) (ha : ab (a' - a) ≤ e) (hb : ab (b' - b) ≤ e) :
    ab (hermite p q f a' b' - hermite p q f a b) ≤ e := by
  have r := share_range h0 h1 h
  unfold hermite; dsimp only
  generalize (f - p.loc) / (q.loc - p.loc) = K at *
  have s0 : 0 ≤ K * K * (3 - 2 * K) := Rat.mul_nonneg (sq_nonneg K) (by grind)
  have s1 : K * K * (3 - 2 * K) ≤ 1 := by
    have := Rat.mul_nonneg (sq_nonneg (1 - K)) (show 0 ≤ 1 + 2 * K by grind); grind
  have := ab_mix_le s0 s1 ha hb
  have e : ∀ X Y a b : Rat, a + K * (b - a) + K * (1 - K) * (X - (b - a) + K * (Y + (b - a) - (X - (b - a)))) =
    (1 - K * K * (3 - 2 * K)) * a + K * K * (3 - 2 * K) * b + K * (1 - K) * (X + K * (Y - X)) := by intro X Y a b; grind
  rw [e, e]
  generalize K * K * (3 - 2 * K) = S at *; generalize K * (1 - K) * _ = Z
  rwa [show (1 - S) * a' + S * b' + Z - ((1 - S) * a + S * b + Z) = (1 - S) * (a' - a) + S * (b' - b) by grind]

/-! ## The polynomials for the ridges -/

/-- a part of the ridges where every spline has one polynomial, in powers of the distance from `x0`. `low` is the first point of all, and `first` is for
the part before it -/
structure Stretch where
  first : Bool
  low : Rat
  lo : Rat
  hi : Rat
  x0 : Rat

def Stretch.In (g : Stretch) (r : Rat) : Prop := g.lo ≤ r ∧ r ≤ g.hi ∧ if g.first then r ≤ g.low else g.low < r ∧ r < g.hi

/-- a polynomial and what is known about the number that cubiomes gets for it -/
abbrev Found := List Rat × Est

def betweenOf (g : Stretch) (p q : Knot) (a b : Found) : Option Found :=
  let w := q.loc - p.loc
  let k := [(g.x0 - p.loc) / w, 1 / w]
  let d := padd b.1 (pscale (-1) a.1)
  let x := padd [p.der * w] (pscale (-1) d)
  let y := padd [-q.der * w] d
  let M := max (a.2.m + a.2.e) (b.2.m + b.2.e)
  let D := a.2.m + a.2.e + (b.2.m + b.2.e)
  let r := (betweenEst w M D p.der q.der).r
  let e := max a.2.e b.2.e
  if betweenFits w M D p.der q.der then
    some (padd (padd a.1 (pmul k d)) (pmul (pmul k (padd [1] (pscale (-1) k))) (padd x (pmul k (padd y (pscale (-1) x))))), ⟨r.m + e, r.e + e⟩)
  else none

def beyondOf (g : Stretch) (p : Knot) (a : Found) : Option Found :=
  if p.der = 0 then some a else
    let s := (Est.just (max (ab (g.lo - p.loc)) (ab (g.hi - p.loc)))).round
    let t := (s.times p.der).round
    if (Est.just (max (ab (g.lo - p.loc)) (ab (g.hi - p.loc)))).fits && (s.times p.der).fits && (a.2.plus t).fits then
      some (padd a.1 [p.der * (g.x0 - p.loc), p.der], (a.2.plus t).round)
    else none

def seekOf (g : Stretch) (val : Kid → Option Found) : List Knot → Option Found
  | p :: q :: l =>
    if q.loc ≤ g.lo then (if l ≠ [] then seekOf g val (q :: l) else none)
    else if p.loc ≤ g.lo ∧ g.hi ≤ q.loc then
      match val p.val, val q.val with
      | some a, some b => betweenOf g p q a b
      | _, _ => none
    else none
  | _ => none

def tierOf (g : Stretch) (val : Kid → Option Found) : List Knot → Option Found
  | [] => none
  | p :: l =>
    let z := l.getLastD p
    if g.first then (if g.low ≤ p.loc then (val p.val).bind (beyondOf g p) else none)
    else if p.loc ≤ g.low then
      if z.loc ≤ g.lo then (val z.val).bind (beyondOf g z)
      else if g.hi ≤ z.loc then seekOf g val (p :: l) else none
    else none

/-- the polynomial of a spline over the ridges, `typ` 2 -/
def pieceOf (g : Stretch) : Nat → Kid → Option Found
  | _, .num v => some ([v], ⟨ab v, 0⟩)
  | 0, .sub _ => none
  | n + 1, .sub i => if (stack i).1 = 2 then tierOf g (pieceOf g n) (stack i).2 else none

/-- `x` is what the game can get for this -/
def Found.For (a : Found) (g : Stretch) (r : Rat) (x : Can Rat) : Prop := ∀ v, x v → a.2.Of v (pval a.1 (r - g.x0))

theorem betweenOf_spec {g : Stretch} {p q : Knot} {a b c : Found} {r a' b' v : Rat} (h : betweenOf g p q a b = some c) (h0 : p.loc ≤ r) (h1 : r ≤ q.loc)
    (ha : a.2.Of a' (pval a.1 (r - g.x0))) (hb : b.2.Of b' (pval b.1 (r - g.x0))) (hv : between all p q r a' b' v) : c.2.Of v (pval c.1 (r - g.x0)) := by
  unfold betweenOf at h
  dsimp only at h
  split at h
  · rename_i hf
    have w0 : 0 < q.loc - p.loc := by unfold betweenFits at hf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hf; grind
    have near := between_off h0 h1 (Rat.le_trans ha.abs (le_max1 _ _)) (Rat.le_trans hb.abs (le_max2 _ _)) (by
      have := ab_sub b' a'; have := ha.abs; have := hb.abs; grind) hf hv
    generalize (betweenEst _ _ _ _ _).r = R at *
    have c1 := hermite_conv h0 h1 (by grind) (Rat.le_trans ha.off (le_max1 _ b.2.e)) (Rat.le_trans hb.off (le_max2 a.2.e _))
    cases h
    generalize hR : hermite p q r a' b' = H' at *
    have hv : hermite p q r (pval a.1 (r - g.x0)) (pval b.1 (r - g.x0)) = pval (padd (padd a.1 (pmul [(g.x0 - p.loc) / (q.loc - p.loc), 1 / (q.loc - p.loc)] (padd b.1 (pscale (-1) a.1))))
        (pmul (pmul [(g.x0 - p.loc) / (q.loc - p.loc), 1 / (q.loc - p.loc)] (padd [1] (pscale (-1) [(g.x0 - p.loc) / (q.loc - p.loc), 1 / (q.loc - p.loc)])))
          (padd (padd [p.der * (q.loc - p.loc)] (pscale (-1) (padd b.1 (pscale (-1) a.1))))
            (pmul [(g.x0 - p.loc) / (q.loc - p.loc), 1 / (q.loc - p.loc)]
              (padd (padd [-q.der * (q.loc - p.loc)] (padd b.1 (pscale (-1) a.1))) (pscale (-1) (padd [p.der * (q.loc - p.loc)] (pscale (-1) (padd b.1 (pscale (-1) a.1)))))))))) (r - g.x0) := by
      simp only [pval_add, pval_mul, pval_scale, pval_one, pval_two]
      have k : (g.x0 - p.loc) / (q.loc - p.loc) + 1 / (q.loc - p.loc) * (r - g.x0) = (r - p.loc) / (q.loc - p.loc) := by
        simp only [Rat.div_def]; grind
      rw [k]; unfold hermite; dsimp only; grind
    rw [hv] at c1
    generalize pval _ (r - g.x0) = V at c1 ⊢
    refine ⟨?_, ?_⟩ <;> dsimp only
    · have := ab_sub H' (H' - V); rw [show H' - (H' - V) = V by grind] at this; have := near.most; grind
    · have := ab_via v H' V; have := near.off; grind
  · cases h

theorem ends_most {x l h c : Rat} (h0 : l ≤ x) (h1 : x ≤ h) : ab (x - c) ≤ max (ab (l - c)) (ab (h - c)) := by
  have := le_max1 (ab (l - c)) (ab (h - c)); have := le_max2 (ab (l - c)) (ab (h - c))
  have := neg_le_ab (l - c); have := le_ab (h - c)
  rw [ab_le]; constructor <;> grind

theorem beyondOf_spec {g : Stretch} {p : Knot} {a c : Found} {r a' v : Rat} (h : beyondOf g p a = some c) (hr : g.In r) (ha : a.2.Of a' (pval a.1 (r - g.x0)))
    (hv : beyond all (fun _ => fun x => x = a') r p v) : c.2.Of v (pval c.1 (r - g.x0)) := by
  obtain ⟨a'', rfl, hv⟩ := hv
  unfold beyondOf at h
  by_cases h0 : p.der = 0
  · rw [ite_eq_left h0] at h hv
    cases h; rw [show v = a'' from hv]; exact ha
  · rw [ite_eq_right h0] at h hv
    dsimp only at h
    split at h
    · rename_i hf
      simp only [Bool.and_eq_true] at hf
      obtain ⟨x, hx, y, hy, hv⟩ := hv
      cases h
      have ex := (Est.Of.just (ends_most (c := p.loc) hr.1 hr.2.1)).wide (Or.inr hx) (fit_le hf.1.1)
      have := (ha.plus ((ex.times p.der).wide hy (fit_le hf.1.2))).wide (Or.inr hv.1) (fit_le hf.2)
      dsimp only
      rwa [pval_add, pval_two, show p.der * (g.x0 - p.loc) + p.der * (r - g.x0) = p.der * (r - p.loc) by grind]
    · cases h

theorem seekOf_spec {g : Stretch} {val : Kid → Can Rat} {val' : Kid → Option Found} {r : Rat} (hr : g.In r) (hg : g.first = false)
    (hv : ∀ k a, val' k = some a → a.For g r (val k)) : ∀ (l : List Knot) {c : Found}, seekOf g val' l = some c → c.For g r (seek all val r l)
  | [], _, h | [_], _, h => by cases h
  | p :: q :: l, c, h => by
    have h3 := hr.2.2
    rw [hg] at h3
    unfold seekOf at h; unfold seek
    split at h
    · rename_i h1
      split at h
      · rename_i h2
        rw [ite_eq_left ⟨h2, Rat.le_trans h1 hr.1⟩]
        exact seekOf_spec hr hg hv (q :: l) h
      · cases h
    · split at h
      · rename_i h1 h2
        split at h
        · rename_i a b ha hb
          rw [ite_eq_right (by have := h3.2; grind)]
          intro v ⟨a', ha', b', hb', hv'⟩
          exact betweenOf_spec h (Rat.le_trans h2.1 hr.1) (Rat.le_trans hr.2.1 h2.2) (hv _ _ ha a' ha') (hv _ _ hb b' hb') hv'
        · cases h
      · cases h

theorem tierOf_spec {g : Stretch} {val : Kid → Can Rat} {val' : Kid → Option Found} {r : Rat} (hr : g.In r)
    (hv : ∀ k a, val' k = some a → a.For g r (val k)) {l : List Knot} {c : Found} (h : tierOf g val' l = some c) : c.For g r (tier all val r l) := by
  have outer : ∀ p : Knot, (val' p.val).bind (beyondOf g p) = some c → c.For g r (beyond all val r p) := by
    intro p h
    rw [Option.bind_eq_some_iff] at h
    obtain ⟨a, h1, h2⟩ := h
    intro v ⟨a', h3, h4⟩
    exact beyondOf_spec h2 hr (hv _ _ h1 a' h3) ⟨a', rfl, h4⟩
  have h3 := hr.2.2
  cases l with
  | nil => cases h
  | cons p l =>
    unfold tierOf at h; unfold tier
    dsimp only at h ⊢
    generalize l.getLastD p = z at *
    split at h
    · rename_i h0
      rw [ite_eq_left h0] at h3
      split at h
      · rename_i h1
        have : r ≤ p.loc := Rat.le_trans h3 h1
        rw [ite_eq_left (Or.inl this), ite_eq_left this]; exact outer p h
      · cases h
    · rename_i h0
      rw [ite_eq_right h0] at h3
      split at h
      · rename_i h1
        have n : ¬ r ≤ p.loc := by have := h3.1; grind
        split at h
        · rename_i h2
          rw [ite_eq_left (Or.inr (Rat.le_trans h2 hr.1)), ite_eq_right n]; exact outer z h
        · split at h
          · rename_i h4
            rw [ite_eq_right (by have := h3.2; grind)]; exact seekOf_spec hr (by simpa using h0) hv _ h
          · cases h
      · cases h

/-- **What `pieceOf` finds is what cubiomes calculates** -/
theorem pieceOf_spec {g : Stretch} {vals : Nat → Rat} (hr : g.In (vals 2)) : ∀ (n : Nat) (k : Kid) (a : Found), pieceOf g n k = some a → a.For g (vals 2) (getSpline all vals n k)
  | n, .num v, a, h => by
    have h : some ([v], (⟨ab v, 0⟩ : Est)) = some a := by cases n <;> exact h
    cases h
    intro w hw
    have hw : w = v := by cases n <;> exact hw
    rw [hw]; dsimp only; rw [pval_one]; exact Est.Of.just Rat.le_refl
  | 0, .sub _, _, h => by cases h
  | n + 1, .sub i, a, h => by
    unfold pieceOf at h; unfold getSpline
    split at h
    · rename_i h2
      rw [h2]; exact tierOf_spec hr (pieceOf_spec hr n) h
    · cases h

end MeasureProof
