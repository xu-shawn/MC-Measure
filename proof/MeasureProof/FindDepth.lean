import MeasureProof.CurvesOk
import MeasureProof.Knots
import MeasureProof.Cells

/-! # The range of the depth

`gameDepth` is what cubiomes calculates for a cell, and `findDepth` the range that tile.c finds for it from the ranges of the climate values. `findDepth_has`
says that the first is in the second. -/

namespace MeasureProof

/-- a number in the C code that ends with `f` -/
def lit (x : Rat) : Rat := toSingle x

/-- `0.6666667f`, the weirdness of the highest ridges, and `0.33333334f` is half of it -/
def crest : Rat := lit (6666667 / 10000000)
theorem crest_val : crest = 11184811 / 16777216 ∧ lit (33333334 / 100000000) = crest / 2 := by decide +kernel

/-- the terrain for the ridges -/
def ridgesX (w : Rat) : Rat := -3 * (ab (ab w - crest) - crest / 2)
/-- one of the splines over erosion, and the whole terrain -/
def erosionX (e r : Rat) (i : Nat) : Rat := smooth (fun k => curveX k r) e (knotsOf (i + 1))
def landX (c e r : Rat) : Rat := smooth (erosionX e r) c (knotsOf 0)

section
variable {m : Type → Type} [Monad m] (A : Arith m)

/-- the third number in `np_param`, for the weirdness `w` -/
def ridges (w : Rat) : m Rat := do A.mul (← A.sub (ab (← A.sub (ab w) crest)) (lit (33333334 / 100000000))) (-3)

/-- `getSplinef(bn->sp, np_param)` -/
def gameLand (c e w : Rat) : m Rat := do
  let r ← ridges A w
  getSpline A (fun i => if i = 0 then c else if i = 1 then e else if i = 2 then r else w) 4 (.sub 0)

/-- `by`: 4 times the height, but not under -64 or over 320 -/
def height (y : Int) : Int := max (-64) (min 320 (4 * y))
/-- the depth in `sampleClimate264` times 10000, before it is rounded towards 0. `y` is in cells -/
def gameDepth (c e w : Rat) (y : Int) : m Rat := do
  let s ← gameLand A c e w
  let p ← A.add (3 / 2) (← A.mul (height y + 64 : Int) (-1 / 128))
  let q ← A.add (lit (-50375 / 100000)) s
  A.mul (← A.add p q) 10000

/-- `d0` in `target_init` -/
def depth0 (y : Int) : m Rat := do A.mul 10000 (← A.sub (lit (49625 / 100000)) (← A.div (height y : Int) 128))

/-- the ranges of continentalness, erosion and ridges in `find_depth` -/
def placeOf (x : Nat → Span) : m (Span × Span × Span) := do
  let k := lit (1 / 10000)
  let c0 ← A.mul (x C).lo k
  let c1 ← A.mul (x C).hi k
  let e0 ← A.mul (x E).lo k
  let e1 ← A.mul (x E).hi k
  let w0 ← A.mul (x W).lo k
  let w1 ← A.mul (x W).hi k
  let a := if w0 < 0 ∧ 0 < w1 then 0 else vmin (ab w0) (ab w1)
  let b := vmax (ab w0) (ab w1)
  let p ← ridges A a
  let q ← ridges A b
  return (⟨c0, c1⟩, ⟨e0, e1⟩, ⟨vmax (vmin p q) (-8), if a < crest ∧ crest < b then 1 else vmax p q⟩)

/-- the rest of it for one lane, where `o` comes from all of them -/
def depthOf (d0 : Rat) (o : Limits) (p : Span × Span × Span) : m Span := do
  let r ← knotsRange A (knotsOf 0) p.1 o.c0 o.c1 fun i => knotsRange A (knotsOf (i + 1)) p.2.1 o.e0 o.e1 fun k => curveRange A o p.2.2 k
  let lo ← A.sub (← A.add d0 (← A.mul 10000 r.lo)) 1
  let hi ← A.add (← A.add d0 (← A.mul 10000 r.hi)) 1
  return ⟨lo, hi⟩

/-- the same for `n` lanes -/
def forLanes {α : Type} (f : Nat → m α) : Nat → m (List α)
  | 0 => pure []
  | n + 1 => do
    let l ← forLanes f n
    let a ← f n
    return l ++ [a]

/-- `lowest` and `highest` in C -/
def lowest (l : List Rat) : Rat := l.foldl vmin (l.headD 0)
def upmost (l : List Rat) : Rat := l.foldl vmax (l.headD 0)
/-- the numbers in `Place` that are for all lanes -/
def limitsOf (l : List (Span × Span × Span)) : Limits where
  c0 := lowest (l.map (·.1.lo))
  c1 := upmost (l.map (·.1.hi))
  e0 := lowest (l.map (·.2.1.lo))
  e1 := upmost (l.map (·.2.1.hi))
  r0 := lowest (l.map (·.2.2.lo))
  r1 := upmost (l.map (·.2.2.hi))
  lo0 := below marks (lowest (l.map (·.2.2.lo)))
  lo1 := below marks (upmost (l.map (·.2.2.lo)))
  hi0 := below marks (lowest (l.map (·.2.2.hi)))
  hi1 := below marks (upmost (l.map (·.2.2.hi)))

/-- `find_depth` for a vector with `n` lanes, where `x k` are the ranges of the climate values in lane `k` -/
def findDepth (d0 : Rat) (n : Nat) (x : Nat → Nat → Span) : m (List Span) := do
  let p ← forLanes (fun k => placeOf A (x k)) n
  forLanes (fun k => depthOf A d0 (limitsOf p) (p.getD k (⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩))) n
end

/-! ## What is checked -/

/-- the lowest and highest value of every curve for ridges from -6 to 1, in thousandths and rounded away from them -/
def curveBounds : List (Int × Int) := [(43, 45), (-223, -222), (-121, -119), (-2036, 691), (-2006, 641), (-223, 101), (-2801, 61), (-2651, 63), (-2651, 1), (-31, 6), (-2751, 61),
  (-2601, 62), (-2601, 101), (-31, 101), (202, 1231), (199, 881), (198, 701), (-2751, 421), (-2601, 431), (-101, 171), (347, 1501), (199, 1001), (-2701, 601), (-2551, 616),
  (-2551, 101), (-51, 171), (-96, 101)]
def curveBound (k : Nat) : Rat × Rat := let b := curveBounds.getD k (0, 0); (b.1 / 1000, b.2 / 1000)
/-- the places where a curve can be highest or lowest -/
def stopsOf (k : Nat) : List Rat := -6 :: topRidge :: turnsOf k
def bounded (k : Nat) : Bool := (stopsOf k).all fun x => decide ((curveBound k).1 + 10 * u ≤ curveX k x) && decide (curveX k x ≤ (curveBound k).2 - 10 * u)

/-- the same for the splines over erosion -/
def erosionBound (i : Nat) : Rat × Rat :=
  let l := (knotsOf (i + 1)).map fun p => curveBound p.2
  (l.foldl (fun a b => min a b.1) 9, l.foldl (fun a b => max a b.2) (-9))

/-- the points of a spline in tile.c are the ones in cubiomes, with slopes of 0 -/
def sameKnots (R : Nat → Kid → Bool) : List Point → List Knot → Bool
  | [], [] => true
  | a :: K, p :: l => decide (a.1 = p.loc) && decide (p.der = 0) && R a.2 p.val && sameKnots R K l
  | _, _ => false
def owns (c : Nat) (k : Kid) : Bool := owners.contains (c, k)
/-- spline `i` over erosion is what cubiomes has at a point of the first one: another spline, or a number -/
def sameErosion (i : Nat) : Kid → Bool
  | .num v => match knotsOf (i + 1) with
    | [p] => owns p.2 (.num v)
    | _ => false
  | .sub j => (stack j).1 == 1 && sameKnots owns (knotsOf (i + 1)) (stack j).2 && !(knotsOf (i + 1)).isEmpty

/-- all that is checked about a spline: its points, the rounding, and that it is not steeper than `L` -/
def outerOk (g : Nat → Rat × Rat) (L : Rat) (K : List Point) : Bool :=
  rising K && knotsFit K && flatFits (281 / 100) (431 / 100) (135 * u) K && steepOk g (1 / 1000) L K

set_option maxRecDepth 100000

theorem bounds_ok : (List.range 27).all bounded = true := by decide +kernel
theorem bounds_most : ∀ k < 27, -2801 / 1000 ≤ (curveBound k).1 ∧ (curveBound k).2 ≤ 1501 / 1000 := by decide +kernel
theorem same_ok : ((stack 0).1 == 0 && sameKnots sameErosion (knotsOf 0) (stack 0).2) = true := by decide +kernel
theorem outer_ok : outerOk erosionBound 37 (knotsOf 0) = true ∧ ∀ i < 10, outerOk curveBound 81 (knotsOf (i + 1)) = true := by decide +kernel
/-- the numbers that the points refer to -/
theorem numbers_ok : (∀ p ∈ knotsOf 0, p.2 < 10 ∧ knotsOf (p.2 + 1) ≠ []) ∧ ∀ i < 10, ∀ p ∈ knotsOf (i + 1), p.2 < 27 := by decide +kernel

theorem knots_end {i : Nat} (h : 10 ≤ i) : knotsOf (i + 1) = [] := by
  unfold knotsOf
  have : Tables.knots.length = 11 := by decide
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl

/-! ## The exact terrain -/

attribute [local irreducible] crest knotsOf stack owners curveX curveBound erosionBound turnsOf

theorem u0 : 0 ≤ u := Rat.le_of_lt u_pos
theorem owners_mem {c : Nat} {k : Kid} (h : owns c k = true) : c < 27 ∧ owned (100 * u) (c, k) = true := by
  have h1 := owners_ok
  rw [List.all_eq_true] at h1
  have := h1 (c, k) (List.contains_iff_mem.1 h)
  rwa [Bool.and_eq_true, decide_eq_true_eq] at this

theorem curve_joined {k : Nat} (h : k < 27) : joined k = true := by
  have := curves_ok k h; unfold curveOk at this; rw [Bool.and_eq_true, Bool.and_eq_true] at this; exact this.1.1

/-- every curve is between its bounds -/
theorem curve_bound {k : Nat} (h : k < 27) {r : Rat} (h0 : -6 ≤ r) (h1 : r ≤ topRidge) : (curveBound k).1 ≤ curveX k r ∧ curveX k r ≤ (curveBound k).2 := by
  have b := bounds_ok
  rw [List.all_eq_true] at b
  have b := b k (List.mem_range.2 h)
  unfold bounded at b
  rw [List.all_eq_true] at b
  have c := curves_ok k h
  unfold curveOk at c; rw [Bool.and_eq_true, Bool.and_eq_true] at c
  obtain ⟨⟨p, p1, p2⟩, ⟨q, q1, q2⟩⟩ := (bends_spec c.1.1 u0 (by decide +kernel) c.1.2).1.stops (lo := -6) (hi := topRidge) (by decide) h0 h1 Rat.le_refl
  have at_stop : ∀ p, Stop (turnsOf k) (-6) topRidge p → (curveBound k).1 + 10 * u ≤ curveX k p ∧ curveX k p ≤ (curveBound k).2 - 10 * u := by
    intro p hp
    have : p ∈ stopsOf k := by
      unfold stopsOf; rcases hp with rfl | rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h.1)
    have := b p this
    rwa [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at this
  have := at_stop p p1; have := at_stop q q1
  constructor <;> grind

theorem curve_most {k : Nat} (h : k < 27) {r : Rat} (h0 : -6 ≤ r) (h1 : r ≤ topRidge) : -2801 / 1000 ≤ curveX k r ∧ curveX k r ≤ 1501 / 1000 := by
  have a := curve_bound h h0 h1; have b := bounds_most k h
  exact ⟨Rat.le_trans b.1 a.1, Rat.le_trans a.2 b.2⟩

theorem fold_min (l : List Point) : ∀ a, (l.foldl (fun a b => min a (curveBound b.2).1) a ≤ a) ∧ ∀ p ∈ l, l.foldl (fun a b => min a (curveBound b.2).1) a ≤ (curveBound p.2).1 := by
  induction l with
  | nil => exact fun a => ⟨Rat.le_refl, fun _ h => by cases h⟩
  | cons q l ih =>
    intro a
    rw [List.foldl_cons]
    have := ih (min a (curveBound q.2).1)
    refine ⟨Rat.le_trans this.1 (Ex.min_le1 _ _), fun p hp => ?_⟩
    rcases List.mem_cons.1 hp with rfl | h
    · exact Rat.le_trans this.1 (Ex.min_le2 _ _)
    · exact this.2 p h
theorem fold_max (l : List Point) : ∀ a, (a ≤ l.foldl (fun a b => max a (curveBound b.2).2) a) ∧ ∀ p ∈ l, (curveBound p.2).2 ≤ l.foldl (fun a b => max a (curveBound b.2).2) a := by
  induction l with
  | nil => exact fun a => ⟨Rat.le_refl, fun _ h => by cases h⟩
  | cons q l ih =>
    intro a
    rw [List.foldl_cons]
    have := ih (max a (curveBound q.2).2)
    refine ⟨Rat.le_trans (le_max1 _ _) this.1, fun p hp => ?_⟩
    rcases List.mem_cons.1 hp with rfl | h
    · exact Rat.le_trans (le_max2 _ _) this.1
    · exact this.2 p h

theorem erosion_bound {i : Nat} (hi : i < 10) (h0 : knotsOf (i + 1) ≠ []) {e r : Rat} (h1 : -6 ≤ r) (h2 : r ≤ topRidge) :
    (erosionBound i).1 ≤ erosionX e r i ∧ erosionX e r i ≤ (erosionBound i).2 := by
  unfold erosionX erosionBound
  dsimp only
  rw [List.foldl_map, List.foldl_map]
  refine smooth_range h0 fun p hp => ?_
  have := curve_bound (numbers_ok.2 i hi p hp) h1 h2
  exact ⟨Rat.le_trans ((fold_min _ _).2 p hp) this.1, Rat.le_trans this.2 ((fold_max _ _).2 p hp)⟩
theorem erosion_most {i : Nat} (hi : i < 10) (h0 : knotsOf (i + 1) ≠ []) {e r : Rat} (h1 : -6 ≤ r) (h2 : r ≤ topRidge) : -2801 / 1000 ≤ erosionX e r i ∧ erosionX e r i ≤ 1501 / 1000 :=
  smooth_range h0 fun p hp => curve_most (numbers_ok.2 i hi p hp) h1 h2

theorem outer_parts {g : Nat → Rat × Rat} {L : Rat} {K : List Point} (h : outerOk g L K = true) :
    rising K = true ∧ knotsFit K = true ∧ flatFits (281 / 100) (431 / 100) (135 * u) K = true ∧ steepOk g (1 / 1000) L K = true := by
  unfold outerOk at h; rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h; exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-- `y` is `x` with an error of at most 5 / 2 in 2^-24, as a part of it. (The rest is for numbers near 0) -/
def Nearly (x y : Rat) : Prop := ab (y - x) ≤ 5 / 2 * u * (ab x + 1 / 1000)

theorem smooth_beside {V : Nat → Rat} {g : Nat → Rat × Rat} {L : Rat} (hL : 0 ≤ L) {K : List Point} (hr : rising K = true) (hs : steepOk g (1 / 1000) L K = true)
    (hg : ∀ p ∈ K, (g p.2).1 ≤ V p.2 ∧ V p.2 ≤ (g p.2).2) {x y : Rat} (h : Nearly x y) : ab (smooth V y K - smooth V x K) ≤ L * (251 / 100 * u) := by
  unfold Nearly at h
  have x0 := ab_nonneg x
  have hu : 5 / 2 * u ≤ 1 / 1000 := by decide +kernel
  have t0 : 0 ≤ 5 / 2 * u := by decide +kernel
  have h' := h
  have key : ∀ z, ab (z - x) ≤ ab (y - x) → (1 - 5 / 2 * u) * (ab x + 1 / 1000) ≤ ab z + 1 / 1000 := by
    intro z hz
    have := ab_sub z (z - x); rw [show z - (z - x) = x by grind] at this; grind
  have w0 : 0 ≤ (1 - 5 / 2 * u) * (ab x + 1 / 1000) := Rat.mul_nonneg (by grind) (by grind)
  have goal : ab (smooth V y K - smooth V x K) * ((1 - 5 / 2 * u) * (ab x + 1 / 1000)) ≤ L * ab (y - x) := by
    rcases Rat.le_total (a := x) (b := y) with c | c
    · have := smooth_move hL w0 hr hs hg c fun z a b => key z (by rw [ab_of_nonneg (show 0 ≤ z - x by grind), ab_of_nonneg (show 0 ≤ y - x by grind)]; grind)
      rwa [ab_of_nonneg (show 0 ≤ y - x by grind)]
    · have := smooth_move hL w0 hr hs hg c fun z a b => key z (by rw [ab_of_nonpos (show z - x ≤ 0 by grind), ab_of_nonpos (show y - x ≤ 0 by grind)]; grind)
      rwa [ab_sub_comm (smooth V y K), ab_sub_comm y x, ab_of_nonneg (show 0 ≤ x - y by grind)]
  have b := Rat.mul_le_mul_of_nonneg_left h hL
  have p : 0 < (1 - 5 / 2 * u) * (ab x + 1 / 1000) := Rat.mul_pos (by grind) (by grind)
  refine Rat.le_of_mul_le_mul_right (Rat.le_trans goal (Rat.le_trans b ?_)) p
  have c : 5 / 2 * u ≤ 251 / 100 * u * (1 - 5 / 2 * u) := by decide +kernel
  have := Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_right c (show 0 ≤ ab x + 1 / 1000 by grind)) hL
  grind

/-- **How much the terrain changes** when the climate values are a little off -/
theorem landX_move {c e r c' e' r' d : Rat} (hc : Nearly c c') (he : Nearly e e') (hr : ab (r' - r) ≤ d) (r0 : -6 ≤ r) (r1 : r ≤ topRidge) (s0 : -8 ≤ r') (s1 : r' ≤ topRidge) :
    ab (landX c' e' r' - landX c e r) ≤ 37 * (251 / 100 * u) + 81 * (251 / 100 * u) + 7 * d := by
  have K0 := numbers_ok.1
  have ne : knotsOf 0 ≠ [] := by decide +kernel
  have o := outer_parts outer_ok.1
  have a := smooth_beside (V := erosionX e r) (by decide) o.1 o.2.2.2 (fun p hp => erosion_bound (K0 p hp).1 (K0 p hp).2 r0 r1) hc
  have b : ab (landX c' e' r - landX c' e r) ≤ 81 * (251 / 100 * u) := smooth_conv ne fun p hp => by
    have i := K0 p hp
    have o := outer_parts (outer_ok.2 p.2 i.1)
    exact smooth_beside (by decide) o.1 o.2.2.2 (fun q hq => curve_bound (numbers_ok.2 p.2 i.1 q hq) r0 r1) he
  have g : ab (landX c' e' r' - landX c' e' r) ≤ 7 * d := smooth_conv ne fun p hp => by
    have i := K0 p hp
    refine smooth_conv i.2 fun q hq => ?_
    have := curveX_move (curves_ok q.2 (numbers_ok.2 p.2 i.1 q hq)) u0 (by decide +kernel) (x := r) (y := r') ⟨by grind, r1⟩ ⟨s0, s1⟩
    have := Rat.mul_le_mul_of_nonneg_left hr (show (0 : Rat) ≤ 7 by decide); grind
  have h1 := ab_via (landX c' e' r') (landX c' e' r) (landX c' e r); have h2 := ab_via (landX c' e' r') (landX c' e r) (landX c e r)
  have a : ab (landX c' e r - landX c e r) ≤ 37 * (251 / 100 * u) := a
  grind

/-! ## The ridges -/

theorem vmax_upto {a b c : Rat} (h : a ≤ c) (k : b ≤ c) : vmax a b ≤ c := by unfold vmax; split <;> assumption

theorem crest_half : lit (33333334 / 100000000) = crest / 2 := crest_val.2
theorem ridgesX_low {w : Rat} (h0 : 0 ≤ w) (h : w ≤ crest) : ridgesX w = 3 * w - 3 / 2 * crest := by
  unfold ridgesX; rw [ab_of_nonneg h0, ab_of_nonpos (by grind)]; grind
theorem ridgesX_high {w : Rat} (h : crest ≤ w) : ridgesX w = 9 / 2 * crest - 3 * w := by
  have : 0 ≤ crest := by decide +kernel
  unfold ridgesX; rw [ab_of_nonneg (show 0 ≤ w by grind), ab_of_nonneg (show 0 ≤ w - crest by grind)]; grind
theorem ridgesX_ab (w : Rat) : ridgesX (ab w) = ridgesX w := by unfold ridgesX; rw [ab_of_nonneg (ab_nonneg w)]
theorem crest_near : 2 / 3 ≤ crest ∧ crest ≤ 2 / 3 + 1 / 3 * u := by decide +kernel

theorem ridgesX_range (w : Rat) : ridgesX w ≤ 3 / 2 * crest := by unfold ridgesX; have := ab_nonneg (ab w - crest); grind
theorem ridgesX_move (w v : Rat) : ab (ridgesX w - ridgesX v) ≤ 3 * ab (w - v) := by
  have h : ∀ x y : Rat, ab (ab x - ab y) ≤ ab (x - y) := fun x y => by
    have := ab_sub x (x - y); have := ab_add y (x - y); rw [show x - (x - y) = y by grind] at *; rw [show y + (x - y) = x by grind] at *; rw [ab_le]; constructor <;> grind
  have a := h (ab w - crest) (ab v - crest); have b := h w v
  rw [show ab w - crest - (ab v - crest) = ab w - ab v by grind] at a
  unfold ridgesX
  rw [show -3 * (ab (ab w - crest) - crest / 2) - -3 * (ab (ab v - crest) - crest / 2) = -3 * (ab (ab w - crest) - ab (ab v - crest)) by grind, ab_mul, show ab (-3 : Rat) = 3 by decide]
  grind

/-- the rounding in it, for a weirdness that the game can have -/
def ridgesEst : Est := ((((Est.just (61 / 25)).round.plus (Est.just (1 / 3 + u))).tight (212 / 100)).round.times (-3)).round
theorem ridges_off {w r : Rat} (hw : ab w ≤ 31 / 10) (h : ridges all w r) : ab (r - ridgesX w) ≤ 21 * u := by
  obtain ⟨a, ha, b, hb, h⟩ := h
  rw [crest_half] at hb
  have cn := crest_near
  have w0 := ab_nonneg w
  have un : u ≤ 1 / 1000 := by decide +kernel
  have A := (Est.Of.just (show ab (ab w - crest) ≤ 61 / 25 by rw [ab_le]; constructor <;> grind)).wide (Or.inr ha) (by decide +kernel)
  have A' : (Est.just (61 / 25)).round.Of (ab a) (ab (ab w - crest)) := by
    refine ⟨by rw [ab_of_nonneg (ab_nonneg _)]; exact A.most, Rat.le_trans ?_ A.off⟩
    generalize ab w - crest = z
    have := ab_sub a (a - z); have := ab_add z (a - z); rw [show a - (a - z) = z by grind] at *; rw [show z + (a - z) = a by grind] at *; rw [ab_le]; constructor <;> grind
  have B := (((A'.minus (Est.Of.just (show ab (crest / 2) ≤ 1 / 3 + u by rw [ab_le]; constructor <;> grind))).tight (m := 212 / 100) (by
    have := A.most; have := ab_nonneg (ab w - crest); have : ab (ab w - crest) ≤ 61 / 25 := A.most
    rw [ab_le]; constructor <;> grind)).wide (Or.inr hb) (by decide +kernel)).times (-3)
  have := (B.wide (r := r) (by rw [Rat.mul_comm (-3) b]; exact h) (by decide +kernel)).off
  exact Rat.le_trans this (by decide +kernel)

/-- far away they are only known to be low -/
theorem ridges_far {w r : Rat} (h0 : 31 / 10 ≤ w) (h1 : w ≤ 100000) (h : ridges all w r) : r ≤ -6 := by
  obtain ⟨a, ha, b, hb, h⟩ := h
  rw [crest_half] at hb
  have cn := crest_near
  rw [ab_of_nonneg (by grind)] at ha
  have un : u ≤ 1 / 1000 := by decide +kernel
  have a1 := ha.part (by rw [ab_of_nonneg (by grind)]; grind)
  rw [ab_of_nonneg (show 0 ≤ w - crest by grind)] at a1
  have a2 := ab_le.1 a1
  have a3 : 243 / 100 ≤ a := by unfold u speck at *; grind
  rw [ab_of_nonneg (by grind)] at hb
  have a4 : a ≤ 200000 := by unfold u speck at *; grind
  have b1 := hb.part (by rw [ab_of_nonneg (by grind)]; grind)
  rw [ab_of_nonneg (show 0 ≤ a - crest / 2 by grind)] at b1
  have b2 := ab_le.1 b1
  have b3 : 209 / 100 ≤ b := by unfold u speck at *; grind
  have b4 : b ≤ 400000 := by unfold u speck at *; grind
  have c1 := near_of_exact h (by rw [ab_of_nonpos (by grind)]; grind)
  rw [ab_of_nonpos (show b * -3 ≤ 0 by grind)] at c1
  have c2 := ab_le.1 c1
  unfold u speck at *; grind

/-- the range of the ridges in `find_depth`, for the weirdness from `w0` to `w1` -/
def ridgesRange (w0 w1 p q : Rat) : Span :=
  let a := if w0 < 0 ∧ 0 < w1 then 0 else vmin (ab w0) (ab w1)
  let b := vmax (ab w0) (ab w1)
  ⟨vmax (vmin p q) (-8), if a < crest ∧ crest < b then 1 else vmax p q⟩

theorem ridgesRange_near {w0 w1 w p q : Rat} (h0 : w0 ≤ w) (h1 : w ≤ w1) (hw : ab w ≤ 299 / 100) (far : w0 + 100 * u ≤ w1) (m0 : ab w0 ≤ 100000) (m1 : ab w1 ≤ 100000)
    (hp : ridges all (if w0 < 0 ∧ 0 < w1 then 0 else vmin (ab w0) (ab w1)) p) (hq : ridges all (vmax (ab w0) (ab w1)) q) :
    ∃ r, (ridgesRange w0 w1 p q).has r ∧ ab (r - ridgesX w) ≤ 21 * u ∧ -8 ≤ (ridgesRange w0 w1 p q).lo ∧ (ridgesRange w0 w1 p q).hi ≤ topRidge ∧ (ridgesRange w0 w1 p q).lo ≤ (ridgesRange w0 w1 p q).hi := by
  unfold ridgesRange
  dsimp only
  have ends : 0 ≤ (if w0 < 0 ∧ 0 < w1 then 0 else vmin (ab w0) (ab w1)) ∧ (if w0 < 0 ∧ 0 < w1 then 0 else vmin (ab w0) (ab w1)) ≤ ab w ∧ ab w ≤ vmax (ab w0) (ab w1) ∧
      ((if w0 < 0 ∧ 0 < w1 then 0 else vmin (ab w0) (ab w1)) = 0 ∨ (if w0 < 0 ∧ 0 < w1 then 0 else vmin (ab w0) (ab w1)) + 100 * u ≤ vmax (ab w0) (ab w1)) ∧ vmax (ab w0) (ab w1) ≤ 100000 := by
    have := ab_nonneg w0; have := ab_nonneg w1
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · split
      · decide
      · unfold vmin; split <;> assumption
    · split
      · exact ab_nonneg w
      · unfold vmin ab at *; grind
    · unfold vmax ab at *; grind
    · split
      · exact Or.inl rfl
      · right; unfold vmin vmax ab at *; grind
    · unfold vmax; split <;> assumption
  generalize (if w0 < 0 ∧ 0 < w1 then 0 else vmin (ab w0) (ab w1)) = a at *; generalize vmax (ab w0) (ab w1) = b at *
  obtain ⟨a0, aw, wb, ab', b1⟩ := ends
  have cn := crest_near
  have un : 0 ≤ u ∧ u ≤ 1 / 100000 := by decide +kernel
  have top : topRidge = 1 + 128 * u := by decide +kernel
  have P := ab_le.1 (ridges_off (by rw [ab_of_nonneg a0]; grind) hp)
  have Q : (b ≤ 31 / 10 ∧ ab (q - ridgesX b) ≤ 21 * u) ∨ (31 / 10 ≤ b ∧ q ≤ -6) := by
    rcases Rat.le_total (a := b) (b := 31 / 10) with h | h
    · exact Or.inl ⟨h, ridges_off (by rw [ab_of_nonneg (by grind)]; exact h) hq⟩
    · exact Or.inr ⟨h, ridges_far h b1 hq⟩
  have W0 := ab_nonneg w
  rw [← ridgesX_ab w]
  generalize ab w = v at *
  clear hp hq m0 m1 h0 h1 far
  -- the ridges at v
  have low : -6 + 21 * u ≤ ridgesX v := by
    rcases Rat.le_total (a := v) (b := crest) with h | h
    · rw [ridgesX_low W0 h]; grind
    · rw [ridgesX_high h]; grind
  have le_lo : vmax (vmin p q) (-8) ≤ ridgesX v + 21 * u := by
    have : vmin p q ≤ ridgesX v + 21 * u := by
      rcases Rat.le_total (a := v) (b := crest) with h | h
      · have := vmin_1 p q; have := ridgesX_low a0 (Rat.le_trans aw h); have := ridgesX_low W0 h; grind
      · have := vmin_2 p q
        rcases Q with ⟨q1, q2⟩ | ⟨q1, q2⟩
        · have := ab_le.1 q2; have := ridgesX_high (Rat.le_trans h wb); have := ridgesX_high h; grind
        · grind
    exact vmax_upto this (by grind)
  have ge_hi : ridgesX v - 21 * u ≤ if a < crest ∧ crest < b then 1 else vmax p q := by
    split
    · have := ridgesX_range v; grind
    · rename_i h
      by_cases c : crest < b
      · have ca : crest ≤ a := by have : ¬ a < crest := fun h' => h ⟨h', c⟩
                                  grind
        have := vmax_1 p q; have := ridgesX_high ca; have := ridgesX_high (Rat.le_trans ca aw); grind
      · have h' : b ≤ crest := by grind
        have := vmax_2 p q
        rcases Q with ⟨q1, q2⟩ | ⟨q1, q2⟩
        · have := ab_le.1 q2; have := ridgesX_low (Rat.le_trans W0 wb) h'; have := ridgesX_low W0 (Rat.le_trans wb h'); grind
        · grind
  have top_p : p ≤ 1 + 22 * u := by have := ridgesX_range a; grind
  have top_q : q ≤ 1 + 22 * u := by
    rcases Q with ⟨q1, q2⟩ | ⟨q1, q2⟩
    · have := ab_le.1 q2; have := ridgesX_range b; grind
    · grind
  have both : vmax (vmin p q) (-8) ≤ if a < crest ∧ crest < b then 1 else vmax p q := by
    have : vmin p q ≤ if a < crest ∧ crest < b then 1 else vmax p q := by
      split
      · rename_i h
        have pa := ridgesX_low a0 (Rat.le_of_lt h.1); have qb := ridgesX_high (Rat.le_of_lt h.2)
        have := vmin_1 p q; have := vmin_2 p q
        rcases Q with ⟨q1, q2⟩ | ⟨q1, q2⟩
        · have := ab_le.1 q2
          rcases ab' with e | e
          · grind
          · rcases Rat.le_total (a := a + 50 * u) (b := crest) with g | g <;> grind
        · grind
      · exact Rat.le_trans (vmin_1 p q) (vmax_1 p q)
    exact vmax_upto this (by grind)
  have hi_top : (if a < crest ∧ crest < b then 1 else vmax p q) ≤ topRidge := by
    rw [top]; split
    · grind
    · unfold vmax; split <;> grind
  have lo_8 : -8 ≤ vmax (vmin p q) (-8) := vmax_2 _ _
  generalize vmax (vmin p q) (-8) = L at *; generalize (if a < crest ∧ crest < b then 1 else vmax p q) = H at *
  refine ⟨if ridgesX v < L then L else if H < ridgesX v then H else ridgesX v, ⟨?_, ?_⟩, ?_, lo_8, hi_top, both⟩
  · dsimp only; split <;> (try split) <;> grind
  · dsimp only; split <;> (try split) <;> grind
  · rw [ab_le]; split <;> (try split) <;> constructor <;> grind

/-! ## The ranges of the climate values -/

/-- a range has every number that is not further than `r` from `V`, and it is not too large -/
structure Covers (s : Span) (V r : Rat) : Prop where
  lo : s.lo ≤ V - r
  hi : V + r ≤ s.hi
  most : s.In 400000000

theorem wider_mono {x y : Rat} (h : x ≤ y) : x + u * ab x ≤ y + u * ab y ∧ x - u * ab x ≤ y - u * ab y := by
  have a := ab_nonneg x; have b := ab_nonneg y
  have : ab x ≤ ab y + (y - x) ∧ ab y ≤ ab x + (y - x) := by constructor <;> (unfold ab; split <;> split <;> grind)
  unfold u; constructor <;> grind

/-- `x * 1e-4f` for the ends of a range: they are around the climate value `c` from cubiomes, that is `v` after it was multiplied by 10000 -/
theorem squeeze {s : Span} {V r c v a b : Rat} (h : Covers s V r) (hv : v = c * 10000 ∨ Rounds (c * 10000) v) (hV : ab (v - V) ≤ r) (r0 : 1 / 10 ≤ r) (r1 : r ≤ 1) (r2 : 100 * u * (ab V + 1) ≤ r)
    (hc : ab c ≤ 100) (ha : a = s.lo * lit (1 / 10000) ∨ Rounds (s.lo * lit (1 / 10000)) a) (hb : b = s.hi * lit (1 / 10000) ∨ Rounds (s.hi * lit (1 / 10000)) b) :
    (∃ c', a ≤ c' ∧ c' ≤ b ∧ Nearly c c') ∧ a + 100 * u ≤ b ∧ ab a ≤ 100000 ∧ ab b ≤ 100000 := by
  have k : 0 ≤ lit (1 / 10000) ∧ 1 - 43 / 100 * u ≤ 10000 * lit (1 / 10000) ∧ 10000 * lit (1 / 10000) ≤ 1 + 43 / 100 * u := by decide +kernel
  generalize lit (1 / 10000) = k at *
  obtain ⟨k0, k1, k2⟩ := k
  have un : 0 ≤ u ∧ u ≤ 1 / 100000 ∧ speck ≤ u / 2000000 ∧ 0 ≤ speck := by decide +kernel
  have kb : 9999 / 100000000 ≤ k ∧ k ≤ 10001 / 100000000 := by constructor <;> grind
  have size : ∀ z, ab z ≤ 400000000 → ab (z * k) ≤ 41000 := fun z hz => by
    have := ab_mul_le hz (show ab k ≤ 10001 / 100000000 by rw [ab_of_nonneg k0]; exact kb.2); grind
  have near : ∀ {z y}, ab z ≤ 400000000 → (y = z * k ∨ Rounds (z * k) y) → ab (y - z * k) ≤ u * ab (z * k) + speck := fun hz hy => near_of_exact hy (Rat.le_trans (size _ hz) (by decide))
  have A := ab_le.1 (near h.most.1 ha); have B := ab_le.1 (near h.most.2 hb)
  have V1 := ab_le.1 hV
  -- the climate value from what it was after multiplying it
  have T : ab (v * k - c) ≤ 144 / 100 * u * ab c + 2 * speck := by
    have n := near_of_exact hv (by rw [ab_mul, show ab (10000 : Rat) = 10000 by decide]; grind)
    rw [ab_mul c, show ab (10000 : Rat) = 10000 by decide] at n
    have p := ab_mul_le n (show ab k ≤ k by rw [ab_of_nonneg k0]; exact Rat.le_refl)
    have q := ab_mul_le (show ab c ≤ ab c from Rat.le_refl) (show ab (10000 * k - 1) ≤ 43 / 100 * u by rw [ab_le]; constructor <;> grind)
    have := ab_add ((v - c * 10000) * k) (c * (10000 * k - 1)); rw [show (v - c * 10000) * k + c * (10000 * k - 1) = v * k - c by grind] at this
    have c0 := Rat.mul_nonneg un.1 (ab_nonneg c)
    have e1 := Rat.mul_le_mul_of_nonneg_left (show 10000 * k ≤ 1001 / 1000 by grind) c0
    have e2 := Rat.mul_le_mul_of_nonneg_left (show k ≤ 1 by grind) un.2.2.2
    grind
  have T' := ab_le.1 T
  have Ta : ab (v * k) ≤ 1001 / 1000 * ab c + 2 * speck := by
    have := ab_add (v * k - c) c; rw [show v * k - c + c = v * k by grind] at this
    have := Rat.mul_le_mul_of_nonneg_right (show 144 / 100 * u ≤ 1 / 1000 by grind) (ab_nonneg c); grind
  have Tu := Rat.mul_le_mul_of_nonneg_left Ta un.1
  have c0 := Rat.mul_nonneg un.1 (ab_nonneg c)
  have us : u * speck ≤ speck := by have := Rat.mul_le_mul_of_nonneg_right (show u ≤ 1 by grind) un.2.2.2; grind
  have low := (wider_mono (Rat.mul_le_mul_of_nonneg_right (show s.lo ≤ v by have := h.lo; grind) k0)).1
  have high := (wider_mono (Rat.mul_le_mul_of_nonneg_right (show v ≤ s.hi by have := h.hi; grind) k0)).2
  have le_a : a ≤ c + 5 / 2 * u * (ab c + 1 / 1000) := by grind
  have ge_b : c - 5 / 2 * u * (ab c + 1 / 1000) ≤ b := by grind
  -- both ends are far from each other
  have far : a + 100 * u ≤ b := by
    have l := (wider_mono (Rat.mul_le_mul_of_nonneg_right h.lo k0)).1
    have g := (wider_mono (Rat.mul_le_mul_of_nonneg_right h.hi k0)).2
    have s1 : ab ((V - r) * k) ≤ (ab V + 1) * k := by have := ab_sub V r; rw [ab_of_nonneg (show 0 ≤ r by grind)] at this; exact ab_mul_le (by grind) (by rw [ab_of_nonneg k0]; exact Rat.le_refl)
    have s2 : ab ((V + r) * k) ≤ (ab V + 1) * k := by have := ab_add V r; rw [ab_of_nonneg (show 0 ≤ r by grind)] at this; exact ab_mul_le (by grind) (by rw [ab_of_nonneg k0]; exact Rat.le_refl)
    have s1 := Rat.mul_le_mul_of_nonneg_left s1 un.1; have s2 := Rat.mul_le_mul_of_nonneg_left s2 un.1
    have s3 := Rat.mul_le_mul_of_nonneg_right r2 k0
    have s4 := Rat.mul_le_mul_of_nonneg_left kb.1 (show 0 ≤ r by grind)
    have s5 : 200 * u ≤ 1 / 10 * (9999 / 100000000) * 19 / 10 := by decide +kernel
    grind
  refine ⟨⟨if c < a then a else if b < c then b else c, ?_, ?_, ?_⟩, far, ?_, ?_⟩
  · split <;> (try split) <;> grind
  · split <;> (try split) <;> grind
  · unfold Nearly; rw [ab_le]; split <;> (try split) <;> constructor <;> grind
  · have := size _ h.most.1; have := near h.most.1 ha; have := ab_add (a - s.lo * k) (s.lo * k); rw [show a - s.lo * k + s.lo * k = a by grind] at this
    have := Rat.mul_le_mul_of_nonneg_left (size _ h.most.1) un.1; grind
  · have := size _ h.most.2; have := near h.most.2 hb; have := ab_add (b - s.hi * k) (s.hi * k); rw [show b - s.hi * k + s.hi * k = b by grind] at this
    have := Rat.mul_le_mul_of_nonneg_left (size _ h.most.2) un.1; grind

/-! ## The terrain in cubiomes -/

theorem level_of {R : Nat → Kid → Bool} : ∀ {K : List Point} {l : List Knot}, sameKnots R K l = true → Level (fun c k => R c k = true) K l
  | [], [], _ => trivial
  | a :: K, p :: l, h => by
    unfold sameKnots at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1.1, h.1.1.2, h.1.2, level_of h.2⟩
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

theorem apart_most {x y e : Rat} (hx : -2801 / 1000 ≤ x ∧ x ≤ 1501 / 1000) (hy : -2801 / 1000 ≤ y ∧ y ≤ 1501 / 1000) (he : e ≤ 235 * u) : ab x + e ≤ 281 / 100 ∧ ab (y - x) + 2 * e ≤ 431 / 100 := by
  have : 235 * u ≤ 1 / 10000 := by decide +kernel
  have : ab x ≤ 2801 / 1000 := by rw [ab_le]; constructor <;> grind
  have : ab (y - x) ≤ 4302 / 1000 := by rw [ab_le]; constructor <;> grind
  constructor <;> grind

theorem sameErosion_num {i : Nat} {k : Kid} (h : sameErosion i k = true) : i < 10 ∧ knotsOf (i + 1) ≠ [] := by
  have ne : knotsOf (i + 1) ≠ [] := by
    intro e
    unfold sameErosion at h; rw [e] at h
    cases k with
    | num v => cases h
    | sub j => simp at h
  exact ⟨by rcases Nat.lt_or_ge i 10 with h | h
            · exact h
            · exact absurd (knots_end h) ne, ne⟩

/-- **The rounding in `getSplinef`** for the whole terrain -/
theorem gameLand_off {c e w s : Rat} (hw : ab w ≤ 299 / 100) (h : gameLand all c e w s) : ∃ r, ab (r - ridgesX w) ≤ 21 * u ∧ -6 ≤ r ∧ r < topRidge ∧ ab (s - landX c e r) ≤ 370 * u := by
  obtain ⟨r, hr, h⟩ := h
  have R := ridges_off (by grind) hr
  have R' := ab_le.1 R
  have un : 0 ≤ u ∧ u ≤ 1 / 100000 ∧ topRidge = 1 + 128 * u := by decide +kernel
  have cn := crest_near
  have r1 : r < topRidge := by have := ridgesX_range w; have := u_pos; grind
  have r0 : -6 ≤ r := by
    have w0 := ab_nonneg w
    rw [← ridgesX_ab w] at R'
    rcases Rat.le_total (a := ab w) (b := crest) with h | h
    · rw [ridgesX_low w0 h] at R'; grind
    · rw [ridgesX_high h] at R'; grind
  refine ⟨r, R, r0, r1, ?_⟩
  have S := same_ok
  rw [Bool.and_eq_true, beq_iff_eq] at S
  have r1' := Rat.le_of_lt r1
  have small : 0 ≤ 135 * u := by decide +kernel
  -- one of the splines over erosion
  have inner : ∀ i k, sameErosion i k = true → ∀ v, getSpline all (fun i => if i = 0 then c else if i = 1 then e else if i = 2 then r else w) 3 k v → ab (v - erosionX e r i) ≤ 235 * u := by
    intro i k hk v hv
    have near : ∀ c' k, owns c' k = true → ∀ v, getSpline all (fun i => if i = 0 then c else if i = 1 then e else if i = 2 then r else w) 2 k v → ab (v - curveX c' r) ≤ 100 * u := by
      intro c' k ho v hv
      have o := owners_mem ho
      exact owned_spec o.2 (curve_joined o.1) (vals := fun i => if i = 0 then c else if i = 1 then e else if i = 2 then r else w) r0 r1 hv
    unfold erosionX
    cases k with
    | num v' =>
      have hk : (match knotsOf (i + 1) with
        | [p] => owns p.2 (.num v')
        | _ => false) = true := hk
      split at hk
      · rename_i p hp
        rw [hp]
        have : ab (v - curveX p.2 r) ≤ 100 * u := near p.2 (.num v') hk v hv
        show ab (v - curveX p.2 r) ≤ _; grind
      · cases hk
    | sub j =>
      have ne := sameErosion_num hk
      have hk : ((stack j).1 == 1 && sameKnots owns (knotsOf (i + 1)) (stack j).2 && !(knotsOf (i + 1)).isEmpty) = true := hk
      rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq] at hk
      have hv : tier all (getSpline all (fun i => if i = 0 then c else if i = 1 then e else if i = 2 then r else w) 2) ((fun i => if i = 0 then c else if i = 1 then e else if i = 2 then r else w) (stack j).1) (stack j).2 v := hv
      rw [hk.1.1] at hv
      have o := outer_parts (outer_ok.2 i ne.1)
      have := tier_flat (V := fun k => curveX k r) (e := 100 * u) (M := 281 / 100) (D := 431 / 100) near
        (fun c' k h => (apart_most (curve_most (owners_mem h).1 r0 r1') (curve_most (owners_mem h).1 r0 r1') (by grind)).1)
        (fun c' k c'' k' h h' => (apart_most (curve_most (owners_mem h).1 r0 r1') (curve_most (owners_mem h').1 r0 r1') (by grind)).2)
        (level_of hk.1.2) ne.2 o.1 o.2.2.1 small hv
      have e2 : 100 * u + 135 * u = 235 * u := by grind
      rw [e2] at this; exact this
  have h : tier all (getSpline all (fun i => if i = 0 then c else if i = 1 then e else if i = 2 then r else w) 3) ((fun i => if i = 0 then c else if i = 1 then e else if i = 2 then r else w) (stack 0).1) (stack 0).2 s := h
  rw [S.1] at h
  have o := outer_parts outer_ok.1
  have most : ∀ i k, sameErosion i k = true → -2801 / 1000 ≤ erosionX e r i ∧ erosionX e r i ≤ 1501 / 1000 := fun i k h => erosion_most (sameErosion_num h).1 (sameErosion_num h).2 r0 r1'
  have := tier_flat (V := erosionX e r) (e := 235 * u) (M := 281 / 100) (D := 431 / 100) inner
    (fun i k h => (apart_most (most i k h) (most i k h) Rat.le_refl).1) (fun i k i' k' h h' => (apart_most (most i k h) (most i' k' h') Rat.le_refl).2)
    (level_of S.2) (by decide +kernel) o.1 o.2.2.1 small h
  have e2 : 235 * u + 135 * u = 370 * u := by grind
  rw [e2] at this; exact this

/-! ## The terrain in tile.c -/

/-- what the two `knots_range` find -/
def landRange (o : Limits) (p : Span × Span × Span) : Can Span :=
  knotsRange all (knotsOf 0) p.1 o.c0 o.c1 fun i => knotsRange all (knotsOf (i + 1)) p.2.1 o.e0 o.e1 fun k => curveRange all o p.2.2 k

theorem landRange_off {o' : Limits} {c e r v : Span} (ho : o'.Ok c e r) (hc : c.In 100000) (he : e.In 100000) (r0 : -8 ≤ r.lo) (r1 : r.hi ≤ topRidge) (h : landRange o' (c, e, r) v)
    {c' e' r' : Rat} (hc' : c.has c') (he' : e.has e') (hr' : r.has r') : v.near (327 * u) (landX c' e' r') ∧ v.In (402 / 100) := by
  have K0 := numbers_ok.1
  have ne : knotsOf 0 ≠ [] := by decide +kernel
  have u1 : 0 ≤ 25 * u ∧ 0 ≤ 25 * u + knotErr ∧ 25 * u + knotErr + knotErr = 327 * u ∧ 4 + 102 * u ≤ 4001 / 1000 := by decide +kernel
  have o := outer_parts outer_ok.1
  have r01 : r.lo ≤ r.hi := Rat.le_trans hr'.1 hr'.2
  have curve : ∀ k < 27, ∀ y, curveRange all o' r k y → (∀ R, r.has R → y.near (25 * u) (curveX k R)) ∧ y.In 4 := by
    intro k hk y hy
    have := curveRange_spec (curves_ok k hk) u0 (by decide +kernel) ho r0 r1 r01 hy
    rwa [show 15 * u + 10 * u = 25 * u by grind] at this
  have inner : ∀ i, (i < 10 ∧ knotsOf (i + 1) ≠ []) → ∀ y, knotsRange all (knotsOf (i + 1)) e o'.e0 o'.e1 (fun k => curveRange all o' r k) y →
      y.near (25 * u + knotErr) (erosionX e' r' i) ∧ y.In (4001 / 1000) := by
    intro i hi y hy
    have o := outer_parts (outer_ok.2 i hi.1)
    have := knotsRange_off (N := fun k => k < 27) (M := 4) (by decide +kernel) (numbers_ok.2 i hi.1) o.2.1 o.1 hi.2 he ho.e0 ho.e1 (fun k hk y hy => (curve k hk y hy).2) hy he'
    exact ⟨this.2 (fun k => curveX k r') _ u1.1 fun k hk y hy => (curve k hk y hy).1 r' hr', ⟨Rat.le_trans this.1.1 u1.2.2.2, Rat.le_trans this.1.2 u1.2.2.2⟩⟩
  have R := knotsRange_off (N := fun i => i < 10 ∧ knotsOf (i + 1) ≠ []) (M := 4001 / 1000) (by decide +kernel) K0 o.2.1 o.1 ne hc ho.c0 ho.c1 (fun i hi y hy => (inner i hi y hy).2) h hc'
  have := R.2 (erosionX e' r') _ u1.2.1 fun i hi y hy => (inner i hi y hy).1
  rw [u1.2.2.1] at this
  have w : 4001 / 1000 + 102 * u ≤ 402 / 100 := by decide +kernel
  exact ⟨this, Rat.le_trans R.1.1 w, Rat.le_trans R.1.2 w⟩

/-! ## All of `find_depth` -/

theorem forLanes_spec {α : Type} {f : Nat → Can α} : ∀ {n : Nat} {l : List α}, forLanes f n l → l.length = n ∧ ∀ k < n, ∀ d, f k (l.getD k d)
  | 0, l, h => by have h : l = [] := h; subst h; exact ⟨rfl, fun k hk => absurd hk (by omega)⟩
  | n + 1, l, ⟨l', h1, a, h2, h3⟩ => by
    have h3 : l = l' ++ [a] := h3
    obtain ⟨i1, i2⟩ := forLanes_spec h1
    subst h3
    refine ⟨by simp [i1], fun k hk d => ?_⟩
    by_cases e : k = n
    · subst e; rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), i1, Nat.sub_self]; exact h2
    · have := i2 k (by omega) d
      rw [List.getD_eq_getElem?_getD] at this ⊢; rwa [List.getElem?_append_left (by omega)]

theorem lowest_le {l : List Rat} {x : Rat} (h : x ∈ l) : lowest l ≤ x := by
  have key : ∀ (l : List Rat) (a : Rat), l.foldl vmin a ≤ a ∧ ∀ x ∈ l, l.foldl vmin a ≤ x := by
    intro l
    induction l with
    | nil => exact fun a => ⟨Rat.le_refl, fun _ h => by cases h⟩
    | cons b l ih =>
      intro a
      rw [List.foldl_cons]
      have := ih (vmin a b)
      refine ⟨Rat.le_trans this.1 (vmin_1 _ _), fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact Rat.le_trans this.1 (vmin_2 _ _)
      · exact this.2 x hx
  exact (key l _).2 x h
theorem le_upmost {l : List Rat} {x : Rat} (h : x ∈ l) : x ≤ upmost l := by
  have key : ∀ (l : List Rat) (a : Rat), a ≤ l.foldl vmax a ∧ ∀ x ∈ l, x ≤ l.foldl vmax a := by
    intro l
    induction l with
    | nil => exact fun a => ⟨Rat.le_refl, fun _ h => by cases h⟩
    | cons b l ih =>
      intro a
      rw [List.foldl_cons]
      have := ih (vmax a b)
      refine ⟨Rat.le_trans (vmax_1 _ _) this.1, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact Rat.le_trans (vmax_2 _ _) this.1
      · exact this.2 x hx
  exact (key l _).2 x h

theorem limits_ok {l : List (Span × Span × Span)} {p : Span × Span × Span} (h : p ∈ l) : (limitsOf l).Ok p.1 p.2.1 p.2.2 := by
  have m : ∀ f : Span × Span × Span → Rat, f p ∈ l.map f := fun f => List.mem_map_of_mem h
  exact {
    c0 := lowest_le (m (·.1.lo)), c1 := le_upmost (m (·.1.hi)), e0 := lowest_le (m (·.2.1.lo)), e1 := le_upmost (m (·.2.1.hi))
    r0 := lowest_le (m (·.2.2.lo)), r1 := le_upmost (m (·.2.2.hi))
    lo0 := below_mono (lowest_le (m (·.2.2.lo))) _, lo1 := below_mono (le_upmost (m (·.2.2.lo))) _
    hi0 := below_mono (lowest_le (m (·.2.2.hi))) _, hi1 := below_mono (le_upmost (m (·.2.2.hi))) _
    most := ⟨below_le marks _, below_le marks _⟩ }

/-- the depth without rounding, times 10000, where `L` is the terrain -/
def depthX (y : Int) (L : Rat) : Rat := 10000 * (49625 / 100000 - (height y : Int) / 128 + L)

theorem height_range (y : Int) : -64 ≤ height y ∧ height y ≤ 320 := by unfold height; omega
theorem height_rat (y : Int) : (-64 : Rat) ≤ (height y : Int) ∧ ((height y : Int) : Rat) ≤ 320 := by
  have := height_range y
  exact ⟨by have : ((-64 : Int) : Rat) ≤ (height y : Int) := by exact_mod_cast this.1
            exact this, by exact_mod_cast this.2⟩

/-- the last operations in cubiomes, with the numbers from 1.5 on and from -0.50375 on -/
def gameSumEst : Est :=
  let p := (((Est.just (3 / 2)).plus (Est.just 3).round).tight (3 / 2)).round
  let q := ((Est.mk (50375 / 100000) (u / 2)).plus ⟨281 / 100, 370 * u⟩).round
  ((p.plus q).round.times 10000).round
theorem gameSum_fits : gameSumEst.e ≤ 10000 * (390 * u) ∧ gameSumEst.m + gameSumEst.e ≤ 4294967296 := by decide +kernel

theorem gameSum_off {y : Int} {s L v : Rat} (hs : ab (s - L) ≤ 370 * u) (hL : ab L ≤ 281 / 100)
    (h : (do let p ← all.add (3 / 2) (← all.mul (height y + 64 : Int) (-1 / 128)); let q ← all.add (lit (-50375 / 100000)) s; all.mul (← all.add p q) 10000 : Can Rat) v) :
    ab (v - depthX y L) ≤ 10000 * (390 * u) := by
  obtain ⟨a, ha, p, hp, q, hq, t, ht, hv⟩ := h
  have H := height_rat y
  have hh : ((height y + 64 : Int) : Rat) = (height y : Int) + 64 := by push_cast; rfl
  rw [hh] at ha
  have k : ab (lit (-50375 / 100000) - -50375 / 100000) ≤ u / 2 := by decide +kernel
  unfold depthX
  generalize lit (-50375 / 100000) = k0 at *
  generalize ((height y : Int) : Rat) = b at *
  have A := (Est.Of.just (show ab ((b + 64) * (-1 / 128)) ≤ 3 by rw [ab_le]; constructor <;> grind)).wide ha (by decide +kernel)
  have P := (((Est.Of.just (show ab (3 / 2 : Rat) ≤ 3 / 2 by decide +kernel)).plus A).tight (m := 3 / 2) (by rw [ab_le]; constructor <;> grind)).wide (Or.inr hp.1) (by decide +kernel)
  have K : (Est.mk (50375 / 100000) (u / 2)).Of k0 (-50375 / 100000) := ⟨by decide +kernel, k⟩
  have Q := (K.plus (show (Est.mk (281 / 100) (370 * u)).Of s L from ⟨hL, hs⟩)).wide (Or.inr hq.1) (by decide +kernel)
  have T := (((P.plus Q).wide (Or.inr ht.1) (by decide +kernel)).times 10000).wide (r := v) (by rw [Rat.mul_comm]; exact hv) (by decide +kernel)
  have := Rat.le_trans T.off gameSum_fits.1
  rwa [show 10000 * (3 / 2 + (b + 64) * (-1 / 128) + (-50375 / 100000 + L)) = 10000 * (49625 / 100000 - b / 128 + L) by grind] at this

/-- `d0` -/
def depth0Est : Est := ((((Est.mk (49625 / 100000) (u / 2)).plus (Est.just (5 / 2)).round).tight (201 / 100)).round.times 10000).round
/-- the last operations of `find_depth` for a number up to 4.02 -/
def endEst : Est := (((depth0Est.plus ((Est.just (402 / 100)).times 10000).round).round).plus (Est.just 1)).round
theorem end_fits : endEst.e ≤ 10000 * (30 * u) := by decide +kernel

theorem depth0_off {y : Int} {d : Rat} (h : depth0 all y d) : depth0Est.Of d (10000 * (49625 / 100000 - (height y : Int) / 128)) := by
  obtain ⟨a, ha, b, hb, hd⟩ := h
  have H := height_rat y
  have k : ab (lit (49625 / 100000) - 49625 / 100000) ≤ u / 2 := by decide +kernel
  generalize lit (49625 / 100000) = k0 at *
  generalize ((height y : Int) : Rat) = t at *
  have A := (Est.Of.just (show ab (t / 128) ≤ 5 / 2 by rw [ab_le]; constructor <;> grind)).wide (Or.inr ha) (by decide +kernel)
  have K : (Est.mk (49625 / 100000) (u / 2)).Of k0 (49625 / 100000) := ⟨by decide +kernel, k⟩
  have B := ((K.minus A).tight (m := 201 / 100) (by rw [ab_le]; constructor <;> grind)).wide (Or.inr hb) (by decide +kernel)
  exact (B.times 10000).wide hd (by decide +kernel)

/-- how `find_depth` ends, for one end of the range. `t` is -1 or 1 -/
theorem end_near {d0 D r a b v t : Rat} (hd : depth0Est.Of d0 D) (hr : ab r ≤ 402 / 100) (ha : all.mul 10000 r a) (hb : all.add d0 a b) (ht : ab t ≤ 1) (hv : Rounds (b + t) v) :
    ab (v - (D + 10000 * r + t)) ≤ 10000 * (30 * u) := by
  have A := ((Est.Of.just hr).times 10000).wide ha (by decide +kernel)
  have B := (hd.plus A).wide (Or.inr hb.1) (by decide +kernel)
  have := ((B.plus (Est.Of.just ht)).wide (Or.inr hv) (by decide +kernel)).off
  exact Rat.le_trans this end_fits

/-- what is known about a lane: `V` are the climate values without rounding and `e` how far they can be off in cubiomes -/
structure LaneOk (x : Nat → Span) (V e : Nat → Rat) : Prop where
  knows : ∀ a, C ≤ a → a < 5 → Covers (x a) (V a) (e a)
  off : ∀ a, C ≤ a → a < 5 → 1 / 10 ≤ e a ∧ e a ≤ 1 ∧ 100 * u * (ab (V a) + 1) ≤ e a

/-- **`find_depth` is right.** `c`, `e` and `w` are the climate values in cubiomes and `v` the same times 10000, and the ranges `x k` have more than just `v` in them, see `LaneOk`. Then
the depth in cubiomes is in the range that comes out for lane `k` -/
theorem findDepth_has {d0 : Rat} {n k : Nat} {x : Nat → Nat → Span} {l : List Span} {y : Int} (h0 : depth0 all y d0) (h : findDepth all d0 n x l) (hk : k < n) {V r v f : Nat → Rat} (hx : LaneOk (x k) V r)
    (hv : ∀ a, C ≤ a → a < 5 → all.mul (f a) 10000 (v a) ∧ ab (v a - V a) ≤ r a) (hf : ab (f C) ≤ 100 ∧ ab (f E) ≤ 100 ∧ ab (f W) ≤ 298 / 100) {d : Rat} (hd : gameDepth all (f C) (f E) (f W) y d) :
    (l.getD k ⟨0, 0⟩).has d := by
  obtain ⟨p, hp, h⟩ := h
  obtain ⟨pn, hp⟩ := forLanes_spec hp
  have hp := hp k hk (⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩)
  have h := (forLanes_spec h).2 k hk ⟨0, 0⟩
  have mem : p.getD k (⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩) ∈ p := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact List.getElem_mem _
  have ok := limits_ok mem
  generalize limitsOf p = o at *
  generalize p.getD k (⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩) = q at *
  obtain ⟨c0, hc0, c1, hc1, e0, he0, e1, he1, w0, hw0, w1, hw1, p1, hp1, q1, hq1, hq⟩ := hp
  obtain ⟨s, hs, a, ha, b, hb, lo, hlo, a', ha', b', hb', hi, hhi, hl⟩ := h
  have hq : q = (⟨c0, c1⟩, ⟨e0, e1⟩, ridgesRange w0 w1 p1 q1) := hq
  subst hq
  -- the three values
  have oC := hx.off C (by decide) (by decide); have oE := hx.off E (by decide) (by decide); have oW := hx.off W (by decide) (by decide)
  have vC := hv C (by decide) (by decide); have vE := hv E (by decide) (by decide); have vW := hv W (by decide) (by decide)
  obtain ⟨⟨c', c1', c2', c3'⟩, _, c4, c5⟩ := squeeze (hx.knows C (by decide) (by decide)) vC.1 vC.2 oC.1 oC.2.1 oC.2.2 hf.1 hc0 hc1
  obtain ⟨⟨e', e1', e2', e3'⟩, _, e4, e5⟩ := squeeze (hx.knows E (by decide) (by decide)) vE.1 vE.2 oE.1 oE.2.1 oE.2.2 hf.2.1 he0 he1
  obtain ⟨⟨w', w1', w2', w3'⟩, far, w4, w5⟩ := squeeze (hx.knows W (by decide) (by decide)) vW.1 vW.2 oW.1 oW.2.1 oW.2.2 (Rat.le_trans hf.2.2 (by decide +kernel)) hw0 hw1
  have un : 0 ≤ u ∧ u ≤ 1 / 100000 := by decide +kernel
  have near_w : ab (w' - f W) ≤ 15 / 2 * u := by
    have := Rat.mul_le_mul_of_nonneg_left (show ab (f W) + 1 / 1000 ≤ 3 by have := hf.2.2; grind) (show 0 ≤ 5 / 2 * u by grind)
    unfold Nearly at w3'; grind
  have sw : ab w' ≤ 299 / 100 := by have := ab_add (w' - f W) (f W); rw [show w' - f W + f W = w' by grind] at this; have := hf.2.2; grind
  obtain ⟨r', r1, r2, r3, r4, _⟩ := ridgesRange_near w1' w2' sw far w4 w5 hp1 hq1
  -- cubiomes
  obtain ⟨t, ht, hd⟩ := hd
  obtain ⟨g, g1, g2, g3, g4⟩ := gameLand_off (Rat.le_trans hf.2.2 (by decide +kernel)) ht
  have ne : knotsOf 0 ≠ [] := by decide +kernel
  have most : ab (landX (f C) (f E) g) ≤ 281 / 100 := by
    have : -2801 / 1000 ≤ landX (f C) (f E) g ∧ landX (f C) (f E) g ≤ 1501 / 1000 := smooth_range ne fun p hp => by
      have := numbers_ok.1 p hp; exact erosion_most this.1 this.2 g2 (Rat.le_of_lt g3)
    rw [ab_le]; constructor <;> grind
  have G := gameSum_off g4 most hd
  -- tile.c
  have T := landRange_off ok ⟨c4, c5⟩ ⟨e4, e5⟩ r3 r4 hs ⟨c1', c2'⟩ ⟨e1', e2'⟩ r1
  have rr : ab (r' - g) ≤ 65 * u := by
    have a := ridgesX_move w' (f W)
    have b := ab_via r' (ridgesX w') g; have c := ab_via (ridgesX w') (ridgesX (f W)) g
    rw [ab_sub_comm (ridgesX (f W)) g] at c; grind
  have M := ab_le.1 (landX_move c3' e3' rr g2 (Rat.le_of_lt g3) (Rat.le_trans r3 r1.1) (Rat.le_trans r1.2 r4))
  have d0 := depth0_off h0
  have L := end_near d0 T.2.1 ha hb (t := -1) (by decide) (show Rounds (b + -1) lo by rw [← Rat.sub_eq_add_neg]; exact hlo)
  have R := end_near d0 T.2.2 ha' hb' (t := 1) (by decide) hhi.1
  have L := ab_le.1 L; have R := ab_le.1 R; have G := ab_le.1 G
  have N := T.1
  unfold depthX at G; unfold Span.near at N
  have fit : 10000 * (390 * u + 30 * u + 327 * u + (37 * (251 / 100 * u) + 81 * (251 / 100 * u) + 7 * (65 * u))) ≤ 1 := by decide +kernel
  rw [show l.getD k ⟨0, 0⟩ = ⟨lo, hi⟩ from hl]
  constructor <;> dsimp only <;> grind

end MeasureProof
