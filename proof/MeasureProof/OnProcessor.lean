import MeasureProof.Measure
import MeasureProof.Processor

/-! # The measurement on a processor

`measure_right` is about every number that is possible with rounding. Here are the ones that a processor gets: every program over `one` gives something that the same program
over `all` can give, as that is true for the single operations (`one_all`). So there is always a run like the one that `measure_right` is about, and with these numbers it says
something about functions that can be run (`measure_right_one`). -/

namespace MeasureProof

/-! ## Programs

A proof goes through the steps of a program. `one_step` knows the programs that were done before. -/

section
variable {α β : Type}
theorem bind_one {x : Can α} {y : Id α} {f : α → Can β} {g : α → Id β} (h : x y) (k : ∀ v, f v (g v)) : (x >>= f) (y >>= g) := ⟨y, h, k y⟩
theorem pure_one (a : α) : (pure a : Can α) (pure a : Id α) := rfl
end

/-- one step of the way through a program. More of them are added below -/
syntax "one_step" : tactic
macro_rules | `(tactic| one_step) => `(tactic| assumption)
macro_rules | `(tactic| one_step) => `(tactic| with_reducible split)
macro_rules | `(tactic| one_step) => `(tactic| with_reducible refine bind_one ?_ fun v => ?_)
macro_rules | `(tactic| one_step) => `(tactic| with_reducible exact pure_one _)
macro_rules | `(tactic| one_step) => `(tactic| with_reducible first | exact add_one _ _ | exact sub_one _ _ | exact mul_one _ _ | exact div_one _ _ | exact float_one _ | exact add2_one _ _ | exact sub2_one _ _ | exact mul2_one _ _ | exact twice_one _ _ | exact frac_one _ _ | exact frac2_one _ _)
/-- `p all` can give what `p one` gives, for a program `p` whose parts are known -/
macro "by_steps" p:ident : tactic => `(tactic| (unfold $p; repeat' one_step))

theorem mixf_one (t a b) : mixf all t a b (mixf one t a b) := by by_steps mixf
macro_rules | `(tactic| one_step) => `(tactic| with_reducible exact mixf_one _ _ _)
theorem smoothstepf_one (x) : smoothstepf all x (smoothstepf one x) := by by_steps smoothstepf
macro_rules | `(tactic| one_step) => `(tactic| with_reducible exact smoothstepf_one _)
theorem FADE_one (t) : FADE all t (FADE one t) := by by_steps FADE
macro_rules | `(tactic| one_step) => `(tactic| with_reducible exact FADE_one _)
theorem gradDotf_one (g x y z) : gradDotf all g x y z (gradDotf one g x y z) := by by_steps gradDotf
macro_rules | `(tactic| one_step) => `(tactic| with_reducible exact gradDotf_one _ _ _ _)
theorem cellNoise_one (g x y z) : cellNoise all g x y z (cellNoise one g x y z) := by by_steps cellNoise
macro_rules | `(tactic| one_step) => `(tactic| with_reducible exact cellNoise_one _ _ _ _)
/-! ## The noises in cubiomes -/

theorem fromCell_one (x) : fromCell all x (fromCell one x) := by by_steps fromCell
macro_rules | `(tactic| one_step) => `(tactic| with_reducible exact fromCell_one _)
theorem samplePerlinf_one (p x y z) : samplePerlinf all p x y z (samplePerlinf one p x y z) := by by_steps samplePerlinf
macro_rules | `(tactic| one_step) => `(tactic| with_reducible exact samplePerlinf_one _ _ _ _)
theorem loop_one {α : Type} (n : Nat) (s : α) {f : Nat → α → Can α} {g : Nat → α → Id α} (h : ∀ i a, f i a (g i a)) : loop n s f (loop n s g) := by
  induction n with
  | zero => exact pure_one _
  | succ n ih => exact bind_one ih fun v => h _ _
macro_rules | `(tactic| one_step) => `(tactic| with_reducible refine loop_one _ _ fun i v => ?_)
theorem doublePerlinf_one (o n x y z) : doublePerlinf all o n x y z (doublePerlinf one o n x y z) := by by_steps doublePerlinf
macro_rules | `(tactic| one_step) => `(tactic| with_reducible exact doublePerlinf_one _ _ _ _ _)
theorem gamePlace_one (o n x z) : gamePlace all o n x z (gamePlace one o n x z) := by by_steps gamePlace
macro_rules | `(tactic| one_step) => `(tactic| with_reducible exact gamePlace_one _ _ _ _)
theorem gameFloat_one (o n p) : gameFloat all o n p (gameFloat one o n p) := by by_steps gameFloat
macro_rules | `(tactic| one_step) => `(tactic| with_reducible exact gameFloat_one _ _ _)
/-! ## The noises in tile.c -/

theorem fadeDouble_one (d) : fadeDouble all d (fadeDouble one d) := by by_steps fadeDouble
macro_rules | `(tactic| one_step) => `(tactic| with_reducible exact fadeDouble_one _)
theorem planeLow_one (a d g) : planeLow all a d g (planeLow one a d g) := by by_steps planeLow
macro_rules | `(tactic| one_step) => `(tactic| with_reducible exact planeLow_one _ _ _)
theorem planeHigh_one (a d g) : planeHigh all a d g (planeHigh one a d g) := by by_steps planeHigh
macro_rules | `(tactic| one_step) => `(tactic| with_reducible exact planeHigh_one _ _ _)
theorem addFlat_one (p q) : addFlat all p q (addFlat one p q) := by by_steps addFlat
macro_rules | `(tactic| one_step) => `(tactic| with_reducible exact addFlat_one _ _)
theorem onPlane_one (n x z) : onPlane all n x z (onPlane one n x z) := by by_steps onPlane
macro_rules | `(tactic| one_step) => `(tactic| with_reducible exact onPlane_one _ _ _)
theorem factors_one (d) : factors all d (factors one d) := by by_steps factors
macro_rules | `(tactic| one_step) => `(tactic| with_reducible exact factors_one _)
theorem lineP_one (p q w) : lineP all p q w (lineP one p q w) := by by_steps lineP
macro_rules | `(tactic| one_step) => `(tactic| with_reducible exact lineP_one _ _ _)
theorem lineQ_one (p q w) : lineQ all p q w (lineQ one p q w) := by by_steps lineQ
macro_rules | `(tactic| one_step) => `(tactic| with_reducible exact lineQ_one _ _ _)
theorem fourProducts_one (n x z) : fourProducts all n x z (fourProducts one n x z) := by by_steps fourProducts
macro_rules | `(tactic| one_step) => `(tactic| with_reducible exact fourProducts_one _ _ _)
theorem cellOf_one (n x z) : cellOf all n x z (cellOf one n x z) := by by_steps cellOf
macro_rules | `(tactic| one_step) => `(tactic| with_reducible exact cellOf_one _ _ _)
/-! ## The polynomials and the ranges -/

theorem through5_one (q g) : through5 all q g (through5 one q g) := by by_steps through5
macro_rules | `(tactic| one_step) => `(tactic| with_reducible exact through5_one _ _)
theorem fivefold_one {f : Nat → Can (Nat → Rat)} {g : Nat → Id (Nat → Rat)} (h : ∀ i, f i (g i)) : fivefold f (fivefold g) := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
  by_steps fivefold
macro_rules | `(tactic| one_step) => `(tactic| with_reducible refine fivefold_one fun i => ?_)
theorem fiveNumbers_one {f : Nat → Can Rat} {g : Nat → Id Rat} (h : ∀ i, f i (g i)) : fiveNumbers f (fiveNumbers g) := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
  by_steps fiveNumbers
macro_rules | `(tactic| one_step) => `(tactic| with_reducible refine fiveNumbers_one fun i => ?_)
theorem fitCo_one (q g) : fitCo all q g (fitCo one q g) := by by_steps fitCo
macro_rules | `(tactic| one_step) => `(tactic| with_reducible exact fitCo_one _ _)
theorem step_one (y x c) : step all y x c (step one y x c) := by by_steps step
macro_rules | `(tactic| one_step) => `(tactic| with_reducible exact step_one _ _ _)
theorem row_one (c x) : row all c x (row one c x) := by by_steps row
macro_rules | `(tactic| one_step) => `(tactic| with_reducible exact row_one _ _)
theorem poly_one (c x z) : poly all c x z (poly one c x z) := by by_steps poly
macro_rules | `(tactic| one_step) => `(tactic| with_reducible exact poly_one _ _ _)
theorem nodes_one (a y G i k) : nodes all a y G i k (nodes one a y G i k) := by by_steps nodes
macro_rules | `(tactic| one_step) => `(tactic| with_reducible exact nodes_one _ _ _ _ _)
theorem splitAt_one (s f o i) : splitAt all s f o i (splitAt one s f o i) := by by_steps splitAt
macro_rules | `(tactic| one_step) => `(tactic| with_reducible exact splitAt_one _ _ _ _)
theorem products_one (a y G x z) : products all a y G x z (products one a y G x z) := by by_steps products
macro_rules | `(tactic| one_step) => `(tactic| with_reducible exact products_one _ _ _ _ _)
theorem shiftProducts_one (a f y G p q r s i j) : shiftProducts all a f y G p q r s i j (shiftProducts one a f y G p q r s i j) := by by_steps shiftProducts
macro_rules | `(tactic| one_step) => `(tactic| with_reducible exact shiftProducts_one _ _ _ _ _ _ _ _ _ _)
theorem addShift_one (o n y p q G r s i j) : addShift all o n y p q G r s i j (addShift one o n y p q G r s i j) := by by_steps addShift
macro_rules | `(tactic| one_step) => `(tactic| with_reducible exact addShift_one _ _ _ _ _ _ _ _ _ _)
theorem inBlock_one (i s) : inBlock all i s (inBlock one i s) := by by_steps inBlock
macro_rules | `(tactic| one_step) => `(tactic| with_reducible exact inBlock_one _ _)
theorem suBy_one (w : World) (tx tz i j) : w.suBy all tx tz i j (w.suBy one tx tz i j) := addShift_one ..
theorem svBy_one (w : World) (tx tz i j) : w.svBy all tx tz i j (w.svBy one tx tz i j) := addShift_one ..
theorem nodeAt_one (s h f o i) : nodeAt all s h f o i (nodeAt one s h f o i) := by by_steps nodeAt
macro_rules | `(tactic| one_step) => `(tactic| with_reducible exact nodeAt_one _ _ _ _ _)
theorem nodeOctave_one (a f h p s t i j) : nodeOctave all a f h p s t i j (nodeOctave one a f h p s t i j) := by by_steps nodeOctave
macro_rules | `(tactic| one_step) => `(tactic| with_reducible exact nodeOctave_one _ _ _ _ _ _ _ _)
theorem onLattice_one (f x l t) : onLattice all f x l t (onLattice one f x l t) := by by_steps onLattice
macro_rules | `(tactic| one_step) => `(tactic| with_reducible exact onLattice_one _ _ _ _)
theorem middle_one (s f o b) : middle all s f o b (middle one s f o b) := by by_steps middle
macro_rules | `(tactic| one_step) => `(tactic| with_reducible exact middle_one _ _ _ _)
theorem octaveAt_one (a f p s t bx bz lu lv tu tv) : octaveAt all a f p s t bx bz lu lv tu tv (octaveAt one a f p s t bx bz lu lv tu tv) := by by_steps octaveAt
macro_rules | `(tactic| one_step) => `(tactic| with_reducible exact octaveAt_one _ _ _ _ _ _ _ _ _ _ _)
theorem sumOver_one {f : Nat → Can Rat} {g : Nat → Id Rat} (h : ∀ i, f i (g i)) : ∀ l, sumOver all f l (sumOver one g l)
  | [] => pure_one _
  | _ :: l => bind_one (sumOver_one h l) fun _ => bind_one (h _) fun _ => add_one _ _
macro_rules | `(tactic| one_step) => `(tactic| with_reducible refine sumOver_one (fun i => ?_) _)
theorem offTerm_one (a f h r o s i) : offTerm all a f h r o s i (offTerm one a f h r o s i) := by by_steps offTerm
macro_rules | `(tactic| one_step) => `(tactic| with_reducible exact offTerm_one _ _ _ _ _ _ _)
theorem nodeSum_one (w : World) (a h l tx tz i j) : w.nodeSum all a h l tx tz i j (w.nodeSum one a h l tx tz i j) := by by_steps World.nodeSum
macro_rules | `(tactic| one_step) => `(tactic| with_reducible exact nodeSum_one ..)
theorem nodes5_one (w : World) (a h l tx tz i j) : w.nodes5 all a h l tx tz i j (w.nodes5 one a h l tx tz i j) := by by_steps World.nodes5
macro_rules | `(tactic| one_step) => `(tactic| with_reducible exact nodes5_one ..)
theorem offSum_one (w : World) (a h l o t b) : w.offSum all a h l o t b (w.offSum one a h l o t b) := by by_steps World.offSum
macro_rules | `(tactic| one_step) => `(tactic| with_reducible exact offSum_one ..)
theorem fitNodes_one (w : World) (a h l tx tz i j) : w.fitNodes all a h l tx tz i j (w.fitNodes one a h l tx tz i j) := by by_steps World.fitNodes
macro_rules | `(tactic| one_step) => `(tactic| with_reducible exact fitNodes_one ..)
theorem fitAxis_one (w : World) (a tx tz i j) : w.fitAxis all a tx tz i j (w.fitAxis one a tx tz i j) := by by_steps World.fitAxis
theorem bothSides_one (x e) : bothSides all x e (bothSides one x e) := by by_steps bothSides
macro_rules | `(tactic| one_step) => `(tactic| with_reducible exact bothSides_one _ _)
theorem blockRange_one (p u v) : blockRange all p u v (blockRange one p u v) := by by_steps blockRange
macro_rules | `(tactic| one_step) => `(tactic| with_reducible exact blockRange_one _ _ _)
theorem polyRange_one (p u v) : polyRange all p u v (polyRange one p u v) := by by_steps polyRange
macro_rules | `(tactic| one_step) => `(tactic| with_reducible exact polyRange_one _ _ _)
theorem coarseRange_one (p u v x) : coarseRange all p u v x (coarseRange one p u v x) := by by_steps coarseRange
macro_rules | `(tactic| one_step) => `(tactic| with_reducible exact coarseRange_one _ _ _ _)
theorem stepRange_one (p r s u v x) : stepRange all p r s u v x (stepRange one p r s u v x) := by by_steps stepRange
macro_rules | `(tactic| one_step) => `(tactic| with_reducible exact stepRange_one _ _ _ _ _ _)
theorem finerRange_one (p r s u v x) : finerRange all p r s u v x (finerRange one p r s u v x) := by by_steps finerRange
macro_rules | `(tactic| one_step) => `(tactic| with_reducible exact finerRange_one _ _ _ _ _ _)
/-! ## The terrain -/

theorem between_one (p q f a b) : between all p q f a b (between one p q f a b) := by by_steps between
macro_rules | `(tactic| one_step) => `(tactic| with_reducible exact between_one _ _ _ _ _)
theorem seek_one {val : Kid → Can Rat} {vone : Kid → Id Rat} (h : ∀ k, val k (vone k)) (f : Rat) : ∀ l, seek all val f l (seek one vone f l)
  | [] => pure_one _
  | [_] => pure_one _
  | p :: q :: l => by
    rw [seek, seek]
    split
    · exact seek_one h f (q :: l)
    · exact bind_one (h _) fun _ => bind_one (h _) fun _ => between_one ..
theorem beyond_one {val : Kid → Can Rat} {vone : Kid → Id Rat} (h : ∀ k, val k (vone k)) (f p) : beyond all val f p (beyond one vone f p) := by
  unfold beyond
  exact bind_one (h _) fun _ => by repeat' one_step
theorem tier_one {val : Kid → Can Rat} {vone : Kid → Id Rat} (h : ∀ k, val k (vone k)) (f) : ∀ l, tier all val f l (tier one vone f l)
  | [] => pure_one _
  | p :: l => by
    unfold tier; dsimp only
    split
    · exact beyond_one h _ _
    · exact seek_one h _ _
theorem getSpline_one (vals) : ∀ n k, getSpline all vals n k (getSpline one vals n k)
  | 0, .num _ => pure_one _
  | _ + 1, .num _ => pure_one _
  | 0, .sub _ => pure_one _
  | n + 1, .sub _ => tier_one (getSpline_one vals n) _ _
macro_rules | `(tactic| one_step) => `(tactic| with_reducible exact getSpline_one _ _ _)
theorem horner_one (d) : ∀ l, horner all d l (horner one d l)
  | [] => pure_one _
  | [_] => pure_one _
  | _ :: c :: l => bind_one (horner_one d (c :: l)) fun _ => bind_one (mul_one _ _) fun _ => add_one _ _
macro_rules | `(tactic| one_step) => `(tactic| with_reducible exact horner_one _ _)
theorem curvePiece_one (k r i) : curvePiece all k r i (curvePiece one k r i) := by by_steps curvePiece
macro_rules | `(tactic| one_step) => `(tactic| with_reducible exact curvePiece_one _ _ _)
theorem curveAt_one (k r i) : ∀ n, curveAt all k r i n (curveAt one k r i n)
  | 0 => curvePiece_one _ _ _
  | n + 1 => bind_one (curveAt_one k r i n) fun _ => bind_one (curvePiece_one _ _ _) fun _ => pure_one _
macro_rules | `(tactic| one_step) => `(tactic| with_reducible exact curveAt_one _ _ _ _)
theorem curveRange_one (o r k) : curveRange all o r k (curveRange one o r k) := by unfold curveRange; exact bind_one (curveAt_one ..) fun _ => bind_one (curveAt_one ..) fun _ => pure_one _
macro_rules | `(tactic| one_step) => `(tactic| with_reducible exact curveRange_one _ _ _)
theorem easeIn_one (k) : easeIn all k (easeIn one k) := by by_steps easeIn
macro_rules | `(tactic| one_step) => `(tactic| with_reducible exact easeIn_one _)
theorem knotRange_one (K x) {f : Nat → Can Span} {g : Nat → Id Span} (h : ∀ i, f i (g i)) (i) : knotRange all K x f i (knotRange one K x g i) := by
  have h1 := h (knot K (leftOf i)).2; have h2 := h (knot K (rightOf K i)).2
  unfold knotRange; dsimp only
  exact bind_one h1 fun _ => by
    split
    · exact pure_one _
    · exact bind_one h2 fun _ => by repeat' one_step
theorem knotLoop_one (K x) {f : Nat → Can Span} {g : Nat → Id Span} (h : ∀ i, f i (g i)) (i) : ∀ n, knotLoop all K x f i n (knotLoop one K x g i n)
  | 0 => bind_one (knotRange_one K x h _) fun _ => pure_one _
  | n + 1 => bind_one (knotLoop_one K x h i n) fun _ => bind_one (knotRange_one K x h _) fun _ => pure_one _
theorem knotsRange_one (K x x0 x1) {f : Nat → Can Span} {g : Nat → Id Span} (h : ∀ i, f i (g i)) : knotsRange all K x x0 x1 f (knotsRange one K x x0 x1 g) := by
  unfold knotsRange; dsimp only
  split
  · exact knotRange_one K x h _
  · exact knotLoop_one K x h _ _
theorem ridges_one (w) : ridges all w (ridges one w) := by by_steps ridges
macro_rules | `(tactic| one_step) => `(tactic| with_reducible exact ridges_one _)
theorem gameLand_one (c e w) : gameLand all c e w (gameLand one c e w) := by by_steps gameLand
macro_rules | `(tactic| one_step) => `(tactic| with_reducible exact gameLand_one _ _ _)
theorem gameDepth_one (c e w y) : gameDepth all c e w y (gameDepth one c e w y) := by by_steps gameDepth
macro_rules | `(tactic| one_step) => `(tactic| with_reducible exact gameDepth_one _ _ _ _)
theorem depth0_one (y) : depth0 all y (depth0 one y) := by by_steps depth0
macro_rules | `(tactic| one_step) => `(tactic| with_reducible exact depth0_one _)
theorem placeOf_one (x) : placeOf all x (placeOf one x) := by by_steps placeOf
macro_rules | `(tactic| one_step) => `(tactic| with_reducible exact placeOf_one _)
theorem depthOf_one (d o p) : depthOf all d o p (depthOf one d o p) := by unfold depthOf; exact bind_one (knotsRange_one _ _ _ _ fun _ => knotsRange_one _ _ _ _ fun _ => curveRange_one ..) fun _ => by repeat' one_step
macro_rules | `(tactic| one_step) => `(tactic| with_reducible exact depthOf_one _ _ _)
theorem forLanes_one {α : Type} {f : Nat → Can α} {g : Nat → Id α} (h : ∀ i, f i (g i)) : ∀ n, forLanes f n (forLanes g n)
  | 0 => pure_one _
  | n + 1 => bind_one (forLanes_one h n) fun _ => bind_one (h _) fun _ => pure_one _
theorem findDepth_one (d0 n x) : findDepth all d0 n x (findDepth one d0 n x) :=
  bind_one (forLanes_one (fun _ => placeOf_one _) _) fun _ => forLanes_one (fun _ => depthOf_one ..) _
theorem mayCave_one (d) : mayCave all d (mayCave one d) := by by_steps mayCave
macro_rules | `(tactic| one_step) => `(tactic| with_reducible exact mayCave_one _)

/-! ## What cubiomes calculates -/

/-- the place where the climate of a cell is taken -/
def World.placeOne (w : World) (x z : Int) : Rat × Rat := MeasureProof.gamePlace one (pairs w.k.shift w.shift) w.k.ns x z
def World.floatOne (w : World) (a : Nat) (x z : Int) : Rat := MeasureProof.gameFloat one (pairs (w.k.oct a) (w.oct a)) (w.k.n a) (w.placeOne x z)
/-- **The climate from cubiomes** at height `y`, in single and double precision like there -/
def World.climate (w : World) (y : Int) : Climate where
  value a x z := one.mul (w.floatOne a x z) 10000
  depth x z := trunc (gameDepth one (w.floatOne C x z) (w.floatOne E x z) (w.floatOne W x z) y)

theorem shows_one (w : World) (y : Int) : w.Shows y (w.climate y) := fun x z _ _ =>
  ⟨w.placeOne x z, fun a => w.floatOne a x z, _, gamePlace_one .., fun _ _ => ⟨gameFloat_one .., mul_one _ _, single_float _⟩, gameDepth_one .., rfl⟩

/-! ## What tile.c calculates -/

/-- cell `n` of block `b` -/
def cellIn (b n : Nat) : Cell := (b % 8 * 8 + n % 8, b / 8 * 8 + n / 8)
/-- the lowest of `t` in a block -/
def least (t : Cell → Rat) (b : Nat) : Rat := (List.range 64).foldl (fun m n => vmin m (t (cellIn b n))) (t (cellIn b 0))

theorem least_spec (t : Cell → Rat) {c : Cell} (hc : c.InTile) : Lowest t c (least t c.block) := by
  have key : ∀ (g : Nat → Rat) (l : List Nat) (m : Rat), l.foldl (fun m n => vmin m (g n)) m ≤ m ∧ (∀ k ∈ l, l.foldl (fun m n => vmin m (g n)) m ≤ g k) ∧
      (l.foldl (fun m n => vmin m (g n)) m = m ∨ ∃ k ∈ l, l.foldl (fun m n => vmin m (g n)) m = g k) := by
    intro g l
    induction l with
    | nil => intro m; exact ⟨Rat.le_refl, (fun _ h => nomatch h), Or.inl rfl⟩
    | cons n l ih =>
      intro m
      obtain ⟨h1, h2, h3⟩ := ih (vmin m (g n))
      have v : vmin m (g n) ≤ m ∧ vmin m (g n) ≤ g n ∧ (vmin m (g n) = m ∨ vmin m (g n) = g n) := by unfold vmin; split <;> grind
      refine ⟨Rat.le_trans h1 v.1, fun k hk => ?_, ?_⟩
      · rcases List.mem_cons.1 hk with rfl | hk
        · exact Rat.le_trans h1 v.2.1
        · exact h2 k hk
      · rcases h3 with h3 | ⟨k, hk, h3⟩
        · rcases v.2.2 with h4 | h4
          · exact Or.inl (h3.trans h4)
          · exact Or.inr ⟨n, List.mem_cons_self, h3.trans h4⟩
        · exact Or.inr ⟨k, List.mem_cons_of_mem _ hk, h3⟩
  obtain ⟨_, h2, h3⟩ := key (fun n => t (cellIn c.block n)) (List.range 64) (t (cellIn c.block 0))
  have hb : c.block < 64 := by unfold Cell.block; unfold Cell.InTile at hc; omega
  have inside : ∀ n < 64, (cellIn c.block n).InTile ∧ (cellIn c.block n).block = c.block := fun n hn => by
    unfold cellIn Cell.InTile; constructor
    · dsimp only; omega
    · show (c.block / 8 * 8 + n / 8) / 8 * 8 + (c.block % 8 * 8 + n % 8) / 8 = c.block; omega
  have e : cellIn c.block (c.2 % 8 * 8 + c.1 % 8) = c := by
    unfold cellIn Cell.block; unfold Cell.InTile at hc
    exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)
  refine ⟨?_, ?_⟩
  · have := h2 (c.2 % 8 * 8 + c.1 % 8) (List.mem_range.2 (by omega)); rwa [e] at this
  · rcases h3 with h3 | ⟨n, hn, h3⟩
    · exact ⟨_, (inside 0 (by decide)).1, (inside 0 (by decide)).2, h3⟩
    · exact ⟨_, (inside n (List.mem_range.1 hn)).1, (inside n (List.mem_range.1 hn)).2, h3⟩

/-- `place` and `fit_axis` -/
def World.workOne (w : World) (tx tz : Int) : Work where
  tu c := inBlock one (c.1 % 8) (w.suBy one tx tz c.1 c.2)
  tv c := inBlock one (c.2 % 8) (w.svBy one tx tz c.1 c.2)
  fit a b := w.fitAxis one a tx tz (b % 8) (b / 8)

/-- `add_octaves` for the octaves from `i` to `j`, where all cells of the block are calculated together -/
def World.sumOne (w : World) (k : Work) (a i j : Nat) (tx tz : Int) (c : Cell) : Rat :=
  sumOver one (fun o => octaveAt one (amp (w.k.oct a) o) (freq (w.k.oct a) o) (w.oct a o) (tile0 tx) (tile0 tz) (c.1 / 8) (c.2 / 8) (least k.tu c.block) (least k.tv c.block) (k.tu c) (k.tv c)) (octaves i j)

theorem sum_one (w : World) (k : Work) (a i j : Nat) (tx tz : Int) {c : Cell} (hc : c.InTile) : w.cellSum a (octaves i j) tx tz k.tu k.tv c (w.sumOne k a i j tx tz c) :=
  sumOver_one (fun _ => ⟨_, _, least_spec _ hc, least_spec _ hc, octaveAt_one ..⟩) _

section
variable (w : World) (k : Work) (tx tz : Int) (a : Nat) (c : Cell)
def Work.first : Piece := (k.fit a c.block).1.within (k.ru c.block) (k.rv c.block)
def Work.second : Piece := (k.fit a c.block).2.within (k.ru c.block) (k.rv c.block)

def World.roughOne : Span := polyRange one (k.second a c) (k.tu c) (k.tv c)
def World.coarseOne : Span := coarseRange one (k.first a c) (k.tu c) (k.tv c) (w.sumOne k a (w.k.coarse a) (2 * w.k.n a) tx tz c)
def World.fullOne : Span := bothSides one (w.sumOne k a 0 (2 * w.k.n a) tx tz c) (w.k.near a)
def World.stepOne (q : Nat) : Span := stepRange one (k.second a c) (w.k.rest a (w.k.end a)) (w.k.rest a q) (k.tu c) (k.tv c) (w.sumOne k a (w.k.end a) q tx tz c)
def World.finerOne (q : Nat) : Span := finerRange one (k.second a c) (w.k.rest a (w.k.end a)) (w.k.rest a q) (k.tu c) (k.tv c) (w.sumOne k a (w.k.end a) q tx tz c)
end

/-- **All ranges of a tile**, in vectors of `n` lanes. It is what tile.c does when it calculates all vectors of a block together -/
def World.tileOne (w : World) (n : Nat) (d0 : Rat) (tx tz : Int) : Views :=
  let k := w.workOne tx tz
  let block := fun a b => blockRange one ((k.fit a b).2.within (k.ru b) (k.rv b)) (k.ru b) (k.rv b)
  let stage := fun m a c => match m with
    | 0 => World.roughOne k a c
    | 1 => if a = C ∧ w.k.end C ≤ 2 * w.k.n C then w.finerOne k tx tz a c (min (w.k.end C + 4) (2 * w.k.n C)) else World.roughOne k a c
    | 2 => w.coarseOne k tx tz a c
    | _ => w.fullOne k tx tz a c
  { block, stage
    rough := fun a c => World.roughOne k a c
    coarse := fun a c => w.coarseOne k tx tz a c
    fine := fun a => decide (w.k.coarse a < 2 * w.k.n a)
    value := fun a c => w.sumOne k a 0 (2 * w.k.n a) tx tz c
    all := fun a c => w.fullOne k tx tz a c
    steps := (fun c => World.roughOne k C c) :: ((List.range (w.k.n C - w.k.end C / 2)).map fun i c => w.stepOne k tx tz C c (min (w.k.end C + 2 * i + 2) (2 * w.k.n C))) ++ [fun c => w.coarseOne k tx tz C c]
    blockDepth := fun b => (findDepth one d0 n fun i a => block a (b / n * n + i)).getD (b % n) ⟨0, 0⟩
    stageDepth := fun m c => (findDepth one d0 n fun i a => stage m a (c.1 / n * n + i, c.2)).getD (c.1 % n) ⟨0, 0⟩ }

theorem made_one (w : World) {n : Nat} (hn : 0 < n) (he : w.k.end C ≤ 2 * w.k.n C) (d0 : Rat) (tx tz : Int) : w.Made (w.workOne tx tz) d0 tx tz (w.tileOne n d0 tx tz) := by
  have rough : ∀ a, ∀ c : Cell, c.InTile → w.Found (w.workOne tx tz) tx tz a c (World.roughOne (w.workOne tx tz) a c) := fun a c hc => .rough (polyRange_one ..)
  have coarse : ∀ a, ∀ c : Cell, c.InTile → w.Found (w.workOne tx tz) tx tz a c (w.coarseOne (w.workOne tx tz) tx tz a c) := fun a c hc =>
    .coarse (List.Perm.refl _) (sum_one w _ a _ _ tx tz hc) (coarseRange_one ..)
  have full : ∀ a, ∀ c : Cell, c.InTile → w.Found (w.workOne tx tz) tx tz a c (w.fullOne (w.workOne tx tz) tx tz a c) := fun a c hc =>
    .full (List.Perm.refl _) (sum_one w _ a _ _ tx tz hc) (bothSides_one ..)
  refine
  { placed := ⟨fun c hc => ⟨_, suBy_one .., inBlock_one ..⟩, fun c hc => ⟨_, svBy_one .., inBlock_one ..⟩⟩
    fit := fun a _ b _ => fitAxis_one ..
    block := fun a _ b _ => Or.inl (blockRange_one ..)
    rough := fun a _ => rough a
    coarse := fun a _ => coarse a
    all := fun a _ c hc => ⟨_, List.Perm.refl _, sum_one w _ a _ _ tx tz hc, bothSides_one ..⟩
    steps := ?_
    stage := ?_
    blockDepth := fun b _ => ⟨n, b % n, _, _, Nat.mod_lt _ hn, findDepth_one .., fun a _ _ => ?_, rfl⟩
    stageDepth := fun m _ c _ => ⟨n, c.1 % n, _, _, Nat.mod_lt _ hn, findDepth_one .., fun a _ _ => ?_, rfl⟩ }
  · intro s hs c hc
    rcases List.mem_append.1 hs with hs | hs
    · rcases List.mem_cons.1 hs with rfl | hs
      · exact rough C c hc
      · obtain ⟨i, _, rfl⟩ := List.mem_map.1 hs
        exact .step (by omega) (by omega) (List.Perm.refl _) (sum_one w _ C _ _ tx tz hc) (stepRange_one ..)
    · rw [List.mem_singleton.1 hs]; exact coarse C c hc
  · intro m _ a _ c hc
    unfold World.tileOne
    dsimp only
    split
    · exact rough a c hc
    · split
      · rename_i h
        obtain ⟨rfl, h⟩ := h
        exact .finer (by omega) (by omega) (List.Perm.refl _) (sum_one w _ C _ _ tx tz hc) (finerRange_one ..)
      · exact rough a c hc
    · exact coarse a c hc
    · exact full a c hc
  · dsimp only; rw [Nat.div_add_mod' b n]; rfl
  · dsimp only; rw [Nat.div_add_mod' c.1 n]; rfl

/-! ## The measurement -/

theorem consts_end : ∀ lb < 2, (consts lb).end C ≤ 2 * (consts lb).n C := by decide +kernel

/-- **MC-Measure counts the right cells**, for numbers like a processor calculates them. `w.climate y` is what cubiomes calculates, and `w.tileOne` has the ranges of a tile.
`measure_right` says the same for every other rounding that is possible, and for ranges that are made in another order -/
theorem measure_right_one {w : World} {lb : Nat} (hb : lb < 2) (hk : w.k = consts lb) (hw : w.Ok) (y : Int)
    {n : Nat} {t : Target} (hs : Setting single n t) (ht : t.depth = mayCave one (depth0 one y))
    {x0 z0 : Int} (start : climateToBiome ((w.climate y).np x0 z0) = t.biome)
    (inside : ∀ x z, InPatch (fun x z => exactState t.biome ((w.climate y).np x z) != 0) x0 z0 x z → Inside x z)
    {p : Patch} (run : Runs (fun tx tz => tileAsker single n t (w.tileOne n (depth0 one y) tx tz) ((w.climate y).tileValue tx tz) ((w.climate y).tileDepth tx tz)) x0 z0 p)
    (done : p.done) (whole : p.capped = false) :
    ∃ l : List (Int × Int), l.Nodup ∧ (∀ x z, (x, z) ∈ l ↔ InPatch (fun x z => exactState t.biome ((w.climate y).np x z) != 0) x0 z0 x z ∧
      climateToBiome ((w.climate y).np x z) = t.biome) ∧ p.count = l.length :=
  measure_right hb hk hw (shows_one w y) hs (depth0_one y) (by rw [ht]; exact mayCave_one _)
    (fun tx tz _ _ => made_one w (by rcases hs.lanes with h | h <;> omega) (by rw [hk]; exact consts_end lb hb) _ tx tz) start inside run done whole
end MeasureProof
