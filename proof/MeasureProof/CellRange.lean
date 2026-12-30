import MeasureProof.Ranges

/-! # Every range has the value from cubiomes in it -/

namespace MeasureProof

/-- the most of `t` in block `b`, `s->ru` or `s->rv` -/
def blockMost (t : Cell → Rat) (b : Nat) : Rat := (List.range 64).foldl (fun m n => vmax m (ab (t (b % 8 * 8 + n % 8, b / 8 * 8 + n / 8)))) 0
/-- `find_range` puts `FAR` in the place of `err` where a polynomial isn't good for all cells of the block -/
def Piece.within (p : Piece) (ru rv : Rat) : Piece := if ru > 2 ∨ rv > 2 then ⟨p.c, FAR⟩ else p

theorem le_vmax (a b : Rat) : a ≤ vmax a b ∧ b ≤ vmax a b := by unfold vmax; split <;> grind
theorem vmax_le {a b c : Rat} (h : a ≤ c) (k : b ≤ c) : vmax a b ≤ c := by unfold vmax; split <;> assumption

theorem blockMost_spec (t : Cell → Rat) {b : Nat} (hb : b < 64) : (∀ c : Cell, c.InTile → c.block = b → ab (t c) ≤ blockMost t b) ∧
    ∀ T, 0 ≤ T → (∀ c : Cell, c.InTile → c.block = b → ab (t c) ≤ T) → blockMost t b ≤ T := by
  have key : ∀ (g : Nat → Rat) (l : List Nat) (m : Rat), m ≤ l.foldl (fun m n => vmax m (g n)) m ∧ (∀ n ∈ l, g n ≤ l.foldl (fun m n => vmax m (g n)) m) ∧
      ∀ T, m ≤ T → (∀ n ∈ l, g n ≤ T) → l.foldl (fun m n => vmax m (g n)) m ≤ T := by
    intro g l
    induction l with
    | nil => intro m; exact ⟨Rat.le_refl, (fun _ h => nomatch h), fun T h _ => h⟩
    | cons n l ih =>
      intro m
      obtain ⟨h1, h2, h3⟩ := ih (vmax m (g n))
      have v := le_vmax m (g n)
      refine ⟨Rat.le_trans v.1 h1, fun k hk => ?_, fun T hm hT => h3 T (vmax_le hm (hT n List.mem_cons_self)) fun k hk => hT k (List.mem_cons_of_mem _ hk)⟩
      rcases List.mem_cons.1 hk with rfl | hk
      · exact Rat.le_trans v.2 h1
      · exact h2 k hk
  obtain ⟨_, h2, h3⟩ := key (fun n => ab (t (b % 8 * 8 + n % 8, b / 8 * 8 + n / 8))) (List.range 64) 0
  constructor
  · intro c hc hb'
    have e : (b % 8 * 8 + (c.2 % 8 * 8 + c.1 % 8) % 8, b / 8 * 8 + (c.2 % 8 * 8 + c.1 % 8) / 8) = c := by
      unfold Cell.block at hb'; unfold Cell.InTile at hc
      refine Prod.ext ?_ ?_ <;> dsimp only <;> omega
    have := h2 (c.2 % 8 * 8 + c.1 % 8) (List.mem_range.2 (by omega))
    rwa [e] at this
  · intro T hT h
    refine h3 T hT fun n hn => h _ ?_ ?_
    · have := List.mem_range.1 hn; unfold Cell.InTile; dsimp only; omega
    · have := List.mem_range.1 hn; unfold Cell.block; dsimp only; omega

/-! ## What is checked about the numbers -/

section
variable (k : Consts) (a : Nat)

/-- the polynomial that `find_range` calculates: without the constant one -/
def withoutFirst (e : Nat → Nat → Est) : Nat → Nat → Est := fun l j => if l + j = 0 then ⟨0, 0⟩ else e l j
/-- what the range of a block needs -/
def blockNeeded : Rat := (gameEst k a).e + roughOff k a + (roughEst k a 0 0).e + 1001 / 1000 * (polyEst 2 (withoutFirst (roughEst k a))).e +
  u * ((roughEst k a 0 0).m + (roughEst k a 0 0).e + 3 * ((err1 k a).m + (err1 k a).e)) + 1 / 1000 + (err1 k a).e

def finerMid (q : Nat) : Est := ((Est.just (k.rest a q)).plus (Est.just (k.rest a (k.end a)))).round
def errFiner (q : Nat) : Est := ((err1 k a).plus (finerMid k a q)).round
/-- the middle of a range, from a polynomial and more octaves -/
def sumEst (e : Nat → Nat → Est) (l : List Nat) : Est := ((polyEst 2 e).plus (valEst k (k.oct a) l)).round

def enough (x e : Est) (off slk : Rat) : Bool := decide (needed k a x e off ≤ slk) && decide (x.m + x.e + (e.m + e.e) ≤ 300000000)
/-- for the polynomials where they don't reach: they are still far under `FAR` -/
def underFar (e : Nat → Nat → Est) : Bool := polyFits 4 e && decide ((polyEst 4 e).m + (polyEst 4 e).e ≤ 50000000) && decide ((e 0 0).m + (e 0 0).e ≤ 1000000)

def axisFits : Bool :=
  let n := 2 * k.n a
  errFits k a && partFits (k.oct a) (k.h a) (k.lows a) && (decide (¬ k.coarse a < k.end a) || partFits (k.oct a) 4 (k.mids a)) &&
  (List.range 5).all (fun l => (List.range 5).all fun j => decide (¬ k.coarse a < k.end a) || ((partEst (k.oct a) 4 (k.mids a) l j).plus (coarseEst k a l j)).fits) &&
  valFits (k.oct a) k (octaves 0 n) && valFits (k.oct a) k (octaves (k.coarse a) n) &&
  enough k a (valEst k (k.oct a) (octaves 0 n)) (Est.just (k.near a)) 0 (k.near a) && decide (0 ≤ k.near a) &&
  polyFits 2 (coarseEst k a) && ((polyEst 2 (coarseEst k a)).plus (valEst k (k.oct a) (octaves (k.coarse a) n))).fits &&
  enough k a (sumEst k a (coarseEst k a) (octaves (k.coarse a) n)) (err0 k a) (coarseOff k a) (k.slack0 a) &&
  polyFits 2 (roughEst k a) && enough k a (polyEst 2 (roughEst k a)) (err1 k a) (roughOff k a) (k.slack a) &&
  polyFits 2 (withoutFirst (roughEst k a)) && decide (blockNeeded k a ≤ k.slack a) && decide ((polyEst 2 (withoutFirst (roughEst k a))).m + (polyEst 2 (withoutFirst (roughEst k a))).e ≤ 50000000) && decide ((err1 k a).m + (err1 k a).e ≤ 50000000) &&
  underFar (coarseEst k a) && underFar (roughEst k a) && polyFits 4 (withoutFirst (roughEst k a)) && decide ((polyEst 4 (withoutFirst (roughEst k a))).m + (polyEst 4 (withoutFirst (roughEst k a))).e ≤ 50000000) &&
  (List.range (n + 1)).all fun q => decide (q < k.end a) || (decide (lsum (fun i => amp (k.oct a) i * perlinMax) (octaves q n) ≤ k.rest a q) && decide (k.rest a q ≤ 1000000) &&
    valFits (k.oct a) k (octaves (k.end a) q) && ((polyEst 2 (roughEst k a)).plus (valEst k (k.oct a) (octaves (k.end a) q))).fits &&
    ((err1 k a).plus (Est.just (k.rest a (k.end a)))).fits && ((errMid4 k a).plus (Est.just (k.rest a q))).fits &&
    ((Est.just (k.rest a q)).plus (Est.just (k.rest a (k.end a)))).fits && ((err1 k a).plus (finerMid k a q)).fits &&
    enough k a (sumEst k a (roughEst k a) (octaves (k.end a) q)) (errStep k a q) (roughOff k a) (k.slack a) &&
    enough k a (sumEst k a (roughEst k a) (octaves (k.end a) q)) (errFiner k a q) (roughOff k a) (k.slack a))
end

structure Enough (k : Consts) (a : Nat) (x e : Est) (off slk : Rat) : Prop where
  fits : needed k a x e off ≤ slk
  size : x.m + x.e + (e.m + e.e) ≤ 300000000
structure UnderFar (e : Nat → Nat → Est) : Prop where
  fits : polyFits 4 e = true
  most : (polyEst 4 e).m + (polyEst 4 e).e ≤ 50000000
  first : (e 0 0).m + (e 0 0).e ≤ 1000000

/-- for the octaves up to `q`, when `q` isn't before `end` -/
structure StepFits (k : Consts) (a q : Nat) : Prop where
  rest : lsum (fun i => amp (k.oct a) i * perlinMax) (octaves q (2 * k.n a)) ≤ k.rest a q
  small : k.rest a q ≤ 1000000
  val : ValFits (k.oct a) k (octaves (k.end a) q)
  sum : ((polyEst 2 (roughEst k a)).plus (valEst k (k.oct a) (octaves (k.end a) q))).fits = true
  err1 : ((err1 k a).plus (Est.just (k.rest a (k.end a)))).fits = true
  err2 : ((errMid4 k a).plus (Est.just (k.rest a q))).fits = true
  err3 : ((Est.just (k.rest a q)).plus (Est.just (k.rest a (k.end a)))).fits = true
  err4 : ((MeasureProof.err1 k a).plus (finerMid k a q)).fits = true
  step : Enough k a (sumEst k a (roughEst k a) (octaves (k.end a) q)) (errStep k a q) (roughOff k a) (k.slack a)
  finer : Enough k a (sumEst k a (roughEst k a) (octaves (k.end a) q)) (errFiner k a q) (roughOff k a) (k.slack a)

structure AxisFits (k : Consts) (a : Nat) : Prop where
  poly : PolyFits k a
  all : ValFits (k.oct a) k (octaves 0 (2 * k.n a))
  fine : ValFits (k.oct a) k (octaves (k.coarse a) (2 * k.n a))
  near : Enough k a (valEst k (k.oct a) (octaves 0 (2 * k.n a))) (Est.just (k.near a)) 0 (k.near a)
  near0 : 0 ≤ k.near a
  coarse2 : polyFits 2 (coarseEst k a) = true
  sum : ((polyEst 2 (coarseEst k a)).plus (valEst k (k.oct a) (octaves (k.coarse a) (2 * k.n a)))).fits = true
  coarse : Enough k a (sumEst k a (coarseEst k a) (octaves (k.coarse a) (2 * k.n a))) (err0 k a) (coarseOff k a) (k.slack0 a)
  rough2 : polyFits 2 (roughEst k a) = true
  rough : Enough k a (polyEst 2 (roughEst k a)) (err1 k a) (roughOff k a) (k.slack a)
  block2 : polyFits 2 (withoutFirst (roughEst k a)) = true
  block : blockNeeded k a ≤ k.slack a
  blockSize : (polyEst 2 (withoutFirst (roughEst k a))).m + (polyEst 2 (withoutFirst (roughEst k a))).e ≤ 50000000
  errSize : (err1 k a).m + (err1 k a).e ≤ 50000000
  coarse4 : UnderFar (coarseEst k a)
  rough4 : UnderFar (roughEst k a)
  block4 : polyFits 4 (withoutFirst (roughEst k a)) = true
  block4Size : (polyEst 4 (withoutFirst (roughEst k a))).m + (polyEst 4 (withoutFirst (roughEst k a))).e ≤ 50000000
  steps : ∀ q ≤ 2 * k.n a, k.end a ≤ q → StepFits k a q

theorem enough_spec {k : Consts} {a : Nat} {x e : Est} {off slk : Rat} (h : enough k a x e off slk = true) : Enough k a x e off slk := by
  unfold enough at h; rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h; exact ⟨h.1, h.2⟩
theorem underFar_spec {e : Nat → Nat → Est} (h : underFar e = true) : UnderFar e := by
  unfold underFar at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact ⟨h.1.1, h.1.2, h.2⟩

theorem axisFits_spec {k : Consts} {a : Nat} (h : axisFits k a = true) : AxisFits k a := by
  unfold axisFits at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩ := h
  have D : ∀ {p : Prop} [Decidable p], decide p = true → p := fun h => of_decide_eq_true h
  refine { poly := ⟨partFits_spec h2, fun hm => ?_, fun hm l hl j hj => ?_, h1⟩, all := valFits_spec h5, fine := valFits_spec h6, near := enough_spec h7, near0 := D h8, coarse2 := h9, sum := h10
           coarse := enough_spec h11, rough2 := h12, rough := enough_spec h13, block2 := h14, block := D h15, blockSize := D h16, errSize := D h17, coarse4 := underFar_spec h18, rough4 := underFar_spec h19
           block4 := h20, block4Size := D h21, steps := fun q hq hq' => ?_ }
  · rw [Bool.or_eq_true, decide_eq_true_eq] at h3; exact partFits_spec (h3.resolve_left fun h => h hm)
  · rw [List.all_eq_true] at h4
    have := h4 l (List.mem_range.2 hl)
    rw [List.all_eq_true] at this
    have := this j (List.mem_range.2 hj)
    rw [Bool.or_eq_true, decide_eq_true_eq] at this; exact this.resolve_left fun h => h hm
  · rw [List.all_eq_true] at h22
    have := h22 q (List.mem_range.2 (by omega))
    rw [Bool.or_eq_true, decide_eq_true_eq] at this
    have := this.resolve_left (by omega)
    simp only [Bool.and_eq_true] at this
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩, g7⟩, g8⟩, g9⟩, g10⟩ := this
    exact ⟨D g1, D g2, valFits_spec g3, g4, g5, g6, g7, g8, enough_spec g9, enough_spec g10⟩

/-! ## The ranges of a cell -/

/-- all that a tile needs -/
structure World.Ready (w : World) (tx tz : Int) (tu tv : Cell → Rat) : Prop where
  ok : w.Ok
  game : w.k.Game
  lines : LinesFit w.k.shift w.k.ns shiftMost reach
  block : (blockEst w.k).m + (blockEst w.k).e ≤ 4
  x : Close tx
  z : Close tz
  placed : w.Placed tx tz tu tv

theorem far_has {y e v : Rat} {s : Span} (h : bothSides all y e s) (hy : ab y ≤ 60000000) (he : 90000000 ≤ e ∧ e ≤ 110000000) (hv : ab v ≤ 1000000) : s.Holds v := by
  refine bothSides_has h (D := 61000000) (B := 170000000) (by have := ab_sub y v; grind) (by rw [ab_of_nonneg (show 0 ≤ e by grind)]; grind) (by decide +kernel) ?_
  have : 61000000 + (u * 170000000 + speck) ≤ 90000000 := by decide +kernel
  grind

/-! ## The range of a polynomial -/

theorem power_most {x r : Rat} (h : ab x ≤ r) : ∀ k, 0 ≤ power r k ∧ ab (power x k) ≤ power r k
  | 0 => ⟨by show (0 : Rat) ≤ 1; decide, by show ab 1 ≤ 1; decide +kernel⟩
  | k + 1 => by
    obtain ⟨h1, h2⟩ := power_most h k
    exact ⟨Rat.mul_nonneg h1 (Rat.le_trans (ab_nonneg _) h), ab_mul_le h2 h⟩

/-- `find_range` leaves out the constant -/
def without (c : Nat → Nat → Rat) : Nat → Nat → Rat := fun l j => if l + j = 0 then 0 else ab (c l j)

/-- how far a polynomial is from its constant -/
theorem powers_range (C : Nat → Nat → Rat) {x z ru rv : Rat} (hx : ab x ≤ ru) (hz : ab z ≤ rv) : ab (powers C x z - C 0 0) ≤ powers (without C) ru rv := by
  have e : powers C x z = powers (fun l j => if l + j = 0 then C 0 0 else 0) x z + powers (fun l j => if l + j = 0 then 0 else C l j) x z := by
    rw [← powers_add]
    unfold powers
    refine sum_congr fun l _ => ?_
    congr 1
    refine sum_congr fun j _ => ?_
    dsimp only
    by_cases h : l + j = 0
    · rw [ite_eq_left h, ite_eq_left h, show l = 0 by omega, show j = 0 by omega, Rat.add_zero]
    · rw [ite_eq_right h, ite_eq_right h, Rat.zero_add]
  have f : powers (fun l j => if l + j = 0 then C 0 0 else 0) x z = C 0 0 := by unfold powers; simp [sum5, power]; grind
  rw [e, f, show ∀ a b : Rat, a + b - a = b from fun a b => by grind]
  unfold powers
  refine Rat.le_trans (ab_sum _ _) (sum_le fun l _ => ab_mul_le (Rat.le_trans (ab_sum _ _) (sum_le fun j _ => ab_mul_le ?_ (power_most hx j).2)) (power_most hz l).2)
  unfold without
  dsimp only
  split
  · decide +kernel
  · exact Rat.le_refl

theorem powers_pos (C : Nat → Nat → Rat) {ru rv : Rat} (hx : 0 ≤ ru) (hz : 0 ≤ rv) : 0 ≤ powers (without C) ru rv := by
  have a : ab 0 ≤ ru := by rw [ab_zero]; exact hx
  have b : ab 0 ≤ rv := by rw [ab_zero]; exact hz
  exact Rat.le_trans (ab_nonneg _) (powers_range C a b)

/-- the number that `find_range` has for both sides is large enough: the constant that it multiplies with makes up for the rounding -/
theorem side_low {y k p e r : Rat} (hk : ab (k - 100001 / 100000) ≤ 1 / 1000000) (hp : p = y * k ∨ Rounds (y * k) p) (hr : Rounds (p + e) r) (hy : ab y ≤ 50000000) (he : ab e ≤ 150000000) {n : Rat} (hn : -n ≤ y)
    (n0 : 0 ≤ n) : y + e - (3 * (u * ab e) + 1 / 2000 + n / 1000) ≤ r - u * ab r ∧ ab r ≤ 210000000 := by
  have K := ab_le.1 hk
  have yk : ab (y * k) ≤ ab y * (100002 / 100000) := ab_mul_le Rat.le_refl (by rw [ab_le]; constructor <;> grind)
  have P := near_of_exact hp (by grind)
  have p1 := Rat.mul_le_mul_of_nonneg_left yk (Rat.le_of_lt u_pos)
  have p2 := ab_add (y * k) (p - y * k); rw [show ∀ x y : Rat, x + (y - x) = y from fun x y => by grind] at p2
  have small : u * (50000000 * (100002 / 100000)) + speck ≤ 10 := by decide +kernel
  have p3 := Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_right hy (show (0 : Rat) ≤ 100002 / 100000 by decide +kernel)) (Rat.le_of_lt u_pos)
  have p4 : ab p ≤ 50010000 := by grind
  have R := hr.part (by have := ab_add p e; grind)
  have r1 := Rat.mul_le_mul_of_nonneg_left (ab_add p e) (Rat.le_of_lt u_pos)
  have r2 := ab_add (p + e) (r - (p + e)); rw [show ∀ x y : Rat, x + (y - x) = y from fun x y => by grind] at r2
  have r3 := Rat.mul_le_mul_of_nonneg_left (show ab p + ab e ≤ 201000000 by grind) (Rat.le_of_lt u_pos)
  have small2 : u * 201000000 + speck ≤ 100 := by decide +kernel
  have r4 : ab r ≤ 210000000 := by have := ab_add p e; grind
  refine ⟨?_, r4⟩
  have small3 : u ≤ 1 / 16000000 ∧ speck ≤ 1 / 1000000 := by decide +kernel
  have E0 := Rat.mul_nonneg (Rat.le_of_lt u_pos) (ab_nonneg e)
  have q1 : ab r ≤ ab p + ab e + 100 := by have := ab_add p e; grind
  have q2 := Rat.mul_le_mul_of_nonneg_left q1 (Rat.le_of_lt u_pos)
  have q3 := Rat.mul_le_mul_of_nonneg_left (show ab p ≤ ab y * (100002 / 100000) + 10 by grind) (Rat.le_of_lt u_pos)
  have a0 := ab_nonneg y
  have q4 : u * ab y ≤ ab y / 16000000 := by
    have := Rat.mul_le_mul_of_nonneg_right (show u ≤ 1 / 16000000 by decide +kernel) a0; grind
  have low := (ab_le.1 R).1; have low2 := (ab_le.1 P).1
  have key : y + ab y / 1000000 - n / 2000 ≤ y * k := by
    rcases Rat.le_total (a := 0) (b := y) with h | h
    · have := Rat.mul_le_mul_of_nonneg_left (show 1000009 / 1000000 ≤ k by grind) h
      rw [ab_of_nonneg h] at *; grind
    · have := Rat.mul_le_mul_of_nonneg_left (show k ≤ 1000011 / 1000000 by grind) (show 0 ≤ -y by grind)
      have e : ab y = -y := by unfold ab; split <;> grind
      rw [e] at *; grind
  have v1 : u * (ab p + ab e) = u * ab p + u * ab e := Rat.mul_add ..
  have v2 : u * (ab p + ab e + 100) = u * ab p + u * ab e + u * 100 := by rw [Rat.mul_add, Rat.mul_add]
  have v3 : u * (ab y * (100002 / 100000) + 10) = u * ab y * (100002 / 100000) + u * 10 := by grind
  have v4 : u * (ab y * (100002 / 100000)) = u * ab y * (100002 / 100000) := by grind
  rw [v1] at r1; rw [v2] at q2; rw [v3] at q3; rw [v4] at p1
  clear v1 v2 v3 v4 yk small small2 r3 r2 r4 q1 K hk P R p2 p3 p4 hp hr
  generalize u * ab y = A at *; generalize u * ab p = B at *; generalize u * ab e = E at *; generalize u * ab r = F at *; generalize u * ab (p + e) = G at *; generalize u * ab (y * k) = H at *
  generalize y * k = Y at *
  grind

section
variable {w : World} {a : Nat} {tx tz : Int} {tu tv : Cell → Rat} {c : Cell} {v : Rat} {s : Span} {p : Piece × Piece} {ru rv : Rat}

/-- the exact climate value -/
def World.cellExact (w : World) (a : Nat) (tx tz : Int) (c : Cell) : Rat := w.cellSome a (octaves 0 (2 * w.k.n a)) tx tz c

theorem cell_game (hr : w.Ready tx tz tu tv) (ha : a < 5) (hc : c.InTile) {q : Rat × Rat} (hq : w.gamePlace (cx tx c.1) (cx tz c.2) q) {f : Rat} (hf : w.gameFloat a q f) (hv : all.mul f 10000 v) :
    (gameEst w.k a).Of v (w.cellExact a tx tz c) ∧ ab f ≤ (floatEst w.k a).m + (floatEst w.k a).e := by
  have := game_value hr.ok hr.game (hr.x.cell hc.1) (hr.z.cell hc.2) hq ha hf hv
  unfold World.exact at this
  rw [← lsum_all] at this
  exact this

theorem cellSome_split {q r t : Nat} (h1 : q ≤ r) (h2 : r ≤ t) : w.cellSome a (octaves q t) tx tz c = w.cellSome a (octaves q r) tx tz c + w.cellSome a (octaves r t) tx tz c := lsum_split _ h1 h2
theorem cellSome_reverse (l : List Nat) : w.cellSome a l.reverse tx tz c = w.cellSome a l tx tz c := lsum_reverse _ l

theorem cellSome_rest (hf : AxisFits w.k a) {q : Nat} (h1 : q ≤ 2 * w.k.n a) (h2 : w.k.end a ≤ q) : ab (w.cellSome a (octaves q (2 * w.k.n a)) tx tz c) ≤ w.k.rest a q := by
  refine Rat.le_trans (Rat.le_trans (ab_lsum _ _) (lsum_le fun i hi => ?_)) (hf.steps q h1 h2).rest
  have hi' : i ∈ octaves 0 (2 * w.k.n a) := by unfold octaves at hi ⊢; rw [List.mem_range'_1] at hi ⊢; omega
  have := Rat.le_of_lt (hf.all.scale i hi').pos
  rw [ab_mul_nonneg this]; exact Rat.mul_le_mul_of_nonneg_left (field_le (w.oct a i).field_two _ _ _) this

theorem small_game (hr : w.Ready tx tz tu tv) (ha : a < 5) (hv : (gameEst w.k a).Of v (w.cellExact a tx tz c)) : ab v ≤ 1000000 := Rat.le_trans hv.abs (hr.game.value a ha)

/-- **All octaves** -/
theorem all_has (hr : w.Ready tx tz tu tv) (hf : AxisFits w.k a) (hc : c.InTile) (hv : (gameEst w.k a).Of v (w.cellExact a tx tz c)) {l : List Nat} (hl : l.Perm (octaves 0 (2 * w.k.n a))) {x : Rat}
    (hx : w.cellSum a l tx tz tu tv c x) (h : bothSides all x (w.k.near a) s) : s.Holds v ∧ s.Holds x := by
  have X := cellSum_off hr.ok hr.lines hr.block hr.x hr.z hr.placed hc hl hf.all hx
  have E : (Est.just (w.k.near a)).Of (w.k.near a) (0 + w.k.near a + 0) := by
    have := just_same (x := w.k.near a) (B := w.k.near a) (by rw [ab_of_nonneg hf.near0]; exact Rat.le_refl)
    rwa [show 0 + w.k.near a + 0 = w.k.near a by grind]
  have zero : ab 0 ≤ (0 : Rat) := by decide +kernel
  have near := hf.near.fits
  refine ⟨has_of h X (V := w.cellExact a tx tz c) (t := 0) (S := 0) (off := 0) ?_ zero E hv near hf.near.size, ?_⟩
  · unfold World.cellExact; rw [show ∀ y : Rat, y - (y - 0) = 0 from fun y => by grind, Rat.add_zero]; exact zero
  · refine bothSides_has h (D := 0) (by rw [show x - x = 0 by grind]; exact zero) (add_le X.abs E.abs) hf.near.size ?_
    unfold needed at near
    have := hv.e0; have := X.e0; have := E.e0
    grind

/-- the polynomials of the block that a cell is in, and `ru` and `rv` for it -/
structure World.Fitted (w : World) (a : Nat) (tx tz : Int) (tu tv : Cell → Rat) (c : Cell) (p : Piece × Piece) (ru rv : Rat) : Prop where
  fit : w.fitAxis all a tx tz (c.1 / 8) (c.2 / 8) p
  ru : ru = blockMost tu c.block
  rv : rv = blockMost tv c.block

theorem Fitted.reach (hr : w.Ready tx tz tu tv) (hc : c.InTile) (h : w.Fitted a tx tz tu tv c p ru rv) : ab (tu c) ≤ ru ∧ ab (tv c) ≤ rv ∧ ru ≤ 4 ∧ rv ≤ 4 := by
  have hb : c.block < 64 := by unfold Cell.block; unfold Cell.InTile at hc; omega
  have P := fun (d : Cell) (hd : d.InTile) => placed_off hr.ok hr.lines hr.block hr.x hr.z hr.placed hd
  obtain ⟨h1, h2⟩ := blockMost_spec tu hb
  obtain ⟨h3, h4⟩ := blockMost_spec tv hb
  rw [h.ru, h.rv]
  exact ⟨h1 c hc rfl, h3 c hc rfl, h2 4 (by decide +kernel) fun d hd _ => Rat.le_trans (P d hd).1.abs hr.block, h4 4 (by decide +kernel) fun d hd _ => Rat.le_trans (P d hd).2.abs hr.block⟩

theorem within_near {q : Piece} (h : ¬ (ru > 2 ∨ rv > 2)) : q.within ru rv = q := ite_eq_right h
theorem within_far {q : Piece} (h : ru > 2 ∨ rv > 2) : q.within ru rv = ⟨q.c, FAR⟩ := ite_eq_left h

/-- the sum of a polynomial and other octaves, where the polynomial doesn't reach -/
theorem far_sum {e : Nat → Nat → Est} (he : UnderFar e) {d D : Nat → Nat → Rat} (hd : ∀ l < 5, ∀ j < 5, (e l j).Of (d l j) (D l j)) {x z y t r : Rat} (hx : ab x ≤ 4) (hz : ab z ≤ 4) (h : poly all d x z y)
    {k : Consts} {o : Nat → Pitch} {l : List Nat} {T : Rat} (hv : ValFits o k l) (ht : (valEst k o l).Of t T) (hr : Rounds (y + t) r) : ab r ≤ 60000000 := by
  have a := Rat.le_trans (poly_off hx hz hd he.fits h).abs he.most
  have b := Rat.le_trans ht.abs (add_le hv.most hv.off)
  have c := ab_add y t
  have d := hr.part (by grind)
  have e := Rat.mul_le_mul_of_nonneg_left (show ab (y + t) ≤ 51048577 by grind) (Rat.le_of_lt u_pos)
  have f := ab_add (y + t) (r - (y + t)); rw [show y + t + (r - (y + t)) = r by grind] at f
  have : u * 51048577 + speck ≤ 1000 := by decide +kernel
  grind

theorem far_err : 90000000 ≤ FAR ∧ FAR ≤ 110000000 := by decide +kernel

/-- **The polynomials of the coarsest octaves, and the others** -/
theorem coarse_has (hr : w.Ready tx tz tu tv) (hf : AxisFits w.k a) (ha : a < 5) (hc : c.InTile) (hv : (gameEst w.k a).Of v (w.cellExact a tx tz c)) (h : w.Fitted a tx tz tu tv c p ru rv) {l : List Nat}
    (hl : l.Perm (octaves (w.k.coarse a) (2 * w.k.n a))) {x : Rat} (hx : w.cellSum a l tx tz tu tv c x) (hs : coarseRange all (p.1.within ru rv) (tu c) (tv c) x s) : s.Holds v := by
  obtain ⟨y, h1, z, h2, h3⟩ := hs
  obtain ⟨t1, t2, r1, r2⟩ := Fitted.reach hr hc h
  obtain ⟨C, C', S, S', c1, c2, e1, e2, P⟩ := fitAxis_off hr.ok hr.lines hr.block hf.poly hr.x hr.z hr.placed (by have := hc.1; omega) (by have := hc.2; omega) h.fit
  have X := cellSum_off hr.ok hr.lines hr.block hr.x hr.z hr.placed hc hl hf.fine hx
  by_cases hfar : ru > 2 ∨ rv > 2
  · rw [within_far hfar] at h1 h3
    exact far_has h3 (far_sum hf.coarse4 c1 (Rat.le_trans t1 r1) (Rat.le_trans t2 r2) h1 hf.fine X h2.near) far_err (small_game hr ha hv)
  · rw [within_near hfar] at h1 h3
    rw [not_or, Rat.not_lt, Rat.not_lt] at hfar
    have u1 := Rat.le_trans t1 hfar.1; have u2 := Rat.le_trans t2 hfar.2
    have Y := (poly_off u1 u2 c1 hf.coarse2 h1).plus X
    have Z := Y.wide (Or.inr h2.near) (of_decide_eq_true hf.sum)
    have b := (P c hc rfl rfl u1 u2).1
    refine has_of h3 Z (V := w.cellExact a tx tz c) (t := 0) (S := S) (r := 0) ?_ (by decide +kernel) (by rwa [Rat.add_zero]) hv hf.coarse.fits hf.coarse.size
    unfold World.cellExact Consts.lows at *
    rw [cellSome_reverse] at b
    rw [cellSome_split (Nat.zero_le _) (Nat.le_trans hf.poly.order.1 hf.poly.order.2)]
    rwa [show ∀ x y z : Rat, x + y - (z + y - 0) = x - z from fun x y z => by grind]

/-- the second polynomial and the exact value, with the octaves that are missing -/
theorem second_split (hf : AxisFits w.k a) {q : Nat} (h1 : q ≤ 2 * w.k.n a) (h2 : w.k.end a ≤ q) :
    w.cellExact a tx tz c - w.cellSome a (octaves q (2 * w.k.n a)) tx tz c = w.cellSome a (w.k.lows a) tx tz c + w.cellSome a (w.k.mids a) tx tz c + w.cellSome a (octaves (w.k.end a) q) tx tz c := by
  unfold World.cellExact Consts.lows Consts.mids
  rw [cellSome_reverse, cellSome_reverse, cellSome_split (Nat.zero_le _) h1, cellSome_split (Nat.zero_le _) h2, cellSome_split (Nat.zero_le _) hf.poly.order.1]
  grind

/-- **The polynomials with all coarse octaves** -/
theorem rough_has (hr : w.Ready tx tz tu tv) (hf : AxisFits w.k a) (ha : a < 5) (hc : c.InTile) (hv : (gameEst w.k a).Of v (w.cellExact a tx tz c)) (h : w.Fitted a tx tz tu tv c p ru rv)
    (hs : polyRange all (p.2.within ru rv) (tu c) (tv c) s) : s.Holds v := by
  obtain ⟨y, h1, h3⟩ := hs
  obtain ⟨t1, t2, r1, r2⟩ := Fitted.reach hr hc h
  obtain ⟨C, C', S, S', c1, c2, e1, e2, P⟩ := fitAxis_off hr.ok hr.lines hr.block hf.poly hr.x hr.z hr.placed (by have := hc.1; omega) (by have := hc.2; omega) h.fit
  by_cases hfar : ru > 2 ∨ rv > 2
  · rw [within_far hfar] at h1 h3
    have := Rat.le_trans (poly_off (Rat.le_trans t1 r1) (Rat.le_trans t2 r2) c2 hf.rough4.fits h1).abs hf.rough4.most
    exact far_has h3 (by grind) far_err (small_game hr ha hv)
  · rw [within_near hfar] at h1 h3
    rw [not_or, Rat.not_lt, Rat.not_lt] at hfar
    have u1 := Rat.le_trans t1 hfar.1; have u2 := Rat.le_trans t2 hfar.2
    refine has_of h3 (poly_off u1 u2 c2 hf.rough2 h1) (V := w.cellExact a tx tz c) (t := w.cellSome a (octaves (w.k.end a) (2 * w.k.n a)) tx tz c) (S := S') ?_ (cellSome_rest hf hf.poly.order.2 (Nat.le_refl _)) e2 hv
      hf.rough.fits hf.rough.size
    rw [second_split hf hf.poly.order.2 (Nat.le_refl _)]
    have b := (P c hc rfl rfl u1 u2).2
    have z : w.cellSome a (octaves (w.k.end a) (w.k.end a)) tx tz c = 0 := by unfold World.cellSome octaves; rw [Nat.sub_self]; rfl
    rwa [z, Rat.add_zero]

theorem rest_same (hf : AxisFits w.k a) {q : Nat} (h1 : q ≤ 2 * w.k.n a) (h2 : w.k.end a ≤ q) : 0 ≤ w.k.rest a q ∧ (Est.just (w.k.rest a q)).Of (w.k.rest a q) (w.k.rest a q) := by
  have : 0 ≤ w.k.rest a q := by
    refine Rat.le_trans (lsum_nonneg fun i hi => ?_) (hf.steps q h1 h2).rest
    have hi' : i ∈ octaves 0 (2 * w.k.n a) := by unfold octaves at hi ⊢; rw [List.mem_range'_1] at hi ⊢; omega
    exact Rat.mul_nonneg (Rat.le_of_lt (hf.all.scale i hi').pos) (by decide +kernel)
  exact ⟨this, just_same (by rw [ab_of_nonneg this]; exact Rat.le_refl)⟩

/-- `FAR` with something added and subtracted -/
theorem far_near {x y r e : Rat} (hx : ab (x - FAR) ≤ e) (hy : ab y ≤ 1000000) (he : e ≤ 3000000) (h : Rounds (x + y) r) : ab (r - FAR) ≤ e + 1000000 + 10 := by
  rw [show FAR = (100000000 : Rat) from rfl] at hx ⊢
  rw [ab_le] at hx hy
  have a : ab (x + y) ≤ 105000000 := by rw [ab_le]; constructor <;> grind
  have b := h.part (by grind)
  have c := Rat.mul_le_mul_of_nonneg_left a (Rat.le_of_lt u_pos)
  have : u * 105000000 + speck ≤ 10 := by decide +kernel
  have d := ab_le.1 (Rat.le_trans b (Rat.le_trans (add_le c Rat.le_refl) this))
  rw [ab_le]; constructor <;> grind

/-- both ways of adding more octaves to the second polynomial -/
theorem step_core (hr : w.Ready tx tz tu tv) (hf : AxisFits w.k a) (ha : a < 5) (hc : c.InTile) (hv : (gameEst w.k a).Of v (w.cellExact a tx tz c)) (h : w.Fitted a tx tz tu tv c p ru rv) {q : Nat}
    (h1 : q ≤ 2 * w.k.n a) (h2 : w.k.end a ≤ q) {l : List Nat} (hl : l.Perm (octaves (w.k.end a) q)) {x y z e : Rat} (hx : w.cellSum a l tx tz tu tv c x) (hy : poly all p.2.c (tu c) (tv c) y) (hz : Rounds (y + x) z)
    (hs : bothSides all z e s) {eE : Est} (hE : Enough w.k a (sumEst w.k a (roughEst w.k a) (octaves (w.k.end a) q)) eE (roughOff w.k a) (w.k.slack a))
    (hfar : ru > 2 ∨ rv > 2 → 90000000 ≤ e ∧ e ≤ 110000000) (hnear : ¬ (ru > 2 ∨ rv > 2) → ∀ S, (err1 w.k a).Of p.2.e (S + w.k.slack a + w.k.rest a (w.k.end a)) → eE.Of e (S + w.k.slack a + w.k.rest a q)) : s.Holds v := by
  obtain ⟨t1, t2, r1, r2⟩ := Fitted.reach hr hc h
  obtain ⟨C, C', S, S', c1, c2, e1, e2, P⟩ := fitAxis_off hr.ok hr.lines hr.block hf.poly hr.x hr.z hr.placed (by have := hc.1; omega) (by have := hc.2; omega) h.fit
  have F := hf.steps q h1 h2
  have X := cellSum_off hr.ok hr.lines hr.block hr.x hr.z hr.placed hc hl F.val hx
  by_cases hd : ru > 2 ∨ rv > 2
  · exact far_has hs (far_sum hf.rough4 c2 (Rat.le_trans t1 r1) (Rat.le_trans t2 r2) hy F.val X hz) (hfar hd) (small_game hr ha hv)
  · have E := hnear hd S' e2
    rw [not_or, Rat.not_lt, Rat.not_lt] at hd
    have u1 := Rat.le_trans t1 hd.1; have u2 := Rat.le_trans t2 hd.2
    refine has_of hs (((poly_off u1 u2 c2 hf.rough2 hy).plus X).wide (Or.inr hz) (of_decide_eq_true F.sum)) (V := w.cellExact a tx tz c) (t := w.cellSome a (octaves q (2 * w.k.n a)) tx tz c) (S := S') ?_
      (cellSome_rest hf h1 h2) E hv hE.fits hE.size
    rw [second_split hf h1 h2]
    have b := (P c hc rfl rfl u1 u2).2
    rwa [show ∀ x y z : Rat, x + y - (z + y) = x - z from fun x y z => by grind]

/-- **These with some more octaves**, in `cell_states` -/
theorem step_has (hr : w.Ready tx tz tu tv) (hf : AxisFits w.k a) (ha : a < 5) (hc : c.InTile) (hv : (gameEst w.k a).Of v (w.cellExact a tx tz c)) (h : w.Fitted a tx tz tu tv c p ru rv) {q : Nat}
    (h1 : q ≤ 2 * w.k.n a) (h2 : w.k.end a ≤ q) {l : List Nat} (hl : l.Perm (octaves (w.k.end a) q)) {x : Rat} (hx : w.cellSum a l tx tz tu tv c x)
    (hs : stepRange all (p.2.within ru rv) (w.k.rest a (w.k.end a)) (w.k.rest a q) (tu c) (tv c) x s) : s.Holds v := by
  obtain ⟨y, i1, z, i2, e, i3, f, i4, i5⟩ := hs
  have F := hf.steps q h1 h2
  obtain ⟨n1, R1⟩ := rest_same hf h1 h2
  obtain ⟨n0, R0⟩ := rest_same hf hf.poly.order.2 (Nat.le_refl _)
  have s1 := F.small; have s0 := (hf.steps _ hf.poly.order.2 (Nat.le_refl _)).small
  refine step_core hr hf ha hc hv h h1 h2 hl hx (y := y) (z := z) ?_ i2.near i5 F.step (fun hd => ?_) (fun hd S hS => ?_)
  · by_cases hd : ru > 2 ∨ rv > 2
    · rwa [within_far hd] at i1
    · rwa [within_near hd] at i1
  · rw [within_far hd] at i3
    have a1 := far_near (x := FAR) (y := - w.k.rest a (w.k.end a)) (e := 0) (by decide +kernel) (by rw [ab_le]; constructor <;> grind) (by decide +kernel) (by rw [← Rat.sub_eq_add_neg]; exact i3)
    have a2 := far_near a1 (y := w.k.rest a q) (by rw [ab_le]; constructor <;> grind) (by decide +kernel) i4.near
    have := ab_le.1 a2; have : FAR = 100000000 := rfl
    constructor <;> grind
  · rw [within_near hd] at i3
    have a1 := (hS.minus R0).wide (Or.inr i3) (of_decide_eq_true F.err1)
    have a2 := (a1.plus R1).wide (Or.inr i4.near) (of_decide_eq_true F.err2)
    rwa [show ∀ x y z : Rat, x + y - y + z = x + z from fun x y z => by grind] at a2

/-- and in `cell_depths` -/
theorem finer_has (hr : w.Ready tx tz tu tv) (hf : AxisFits w.k a) (ha : a < 5) (hc : c.InTile) (hv : (gameEst w.k a).Of v (w.cellExact a tx tz c)) (h : w.Fitted a tx tz tu tv c p ru rv) {q : Nat}
    (h1 : q ≤ 2 * w.k.n a) (h2 : w.k.end a ≤ q) {l : List Nat} (hl : l.Perm (octaves (w.k.end a) q)) {x : Rat} (hx : w.cellSum a l tx tz tu tv c x)
    (hs : finerRange all (p.2.within ru rv) (w.k.rest a (w.k.end a)) (w.k.rest a q) (tu c) (tv c) x s) : s.Holds v := by
  obtain ⟨y, i1, z, i2, e, i3, f, i4, i5⟩ := hs
  have F := hf.steps q h1 h2
  obtain ⟨n1, R1⟩ := rest_same hf h1 h2
  obtain ⟨n0, R0⟩ := rest_same hf hf.poly.order.2 (Nat.le_refl _)
  have s1 := F.small; have s0 := (hf.steps _ hf.poly.order.2 (Nat.le_refl _)).small
  have a1 := (R1.minus R0).wide (Or.inr i3) (of_decide_eq_true F.err3)
  refine step_core hr hf ha hc hv h h1 h2 hl hx (y := y) (z := z) ?_ i2.near i5 F.finer (fun hd => ?_) (fun hd S hS => ?_)
  · by_cases hd : ru > 2 ∨ rv > 2
    · rwa [within_far hd] at i1
    · rwa [within_near hd] at i1
  · rw [within_far hd] at i4
    have m : ab (w.k.rest a q - w.k.rest a (w.k.end a)) ≤ 1000000 := by rw [ab_le]; constructor <;> grind
    have b := i3.part (by grind)
    have c := Rat.mul_le_mul_of_nonneg_left m (Rat.le_of_lt u_pos)
    have t : u * 1000000 + speck ≤ 1 := by decide +kernel
    have g : ab e ≤ 1000001 := by
      have := ab_add (w.k.rest a q - w.k.rest a (w.k.end a)) (e - (w.k.rest a q - w.k.rest a (w.k.end a)))
      rw [show ∀ x y : Rat, x + (y - x) = y from fun x y => by grind] at this; grind
    have f0 : FAR = 100000000 := rfl
    have g' := ab_le.1 g
    have m2 : ab (FAR + e) ≤ 105000000 := by rw [f0, ab_le]; constructor <;> grind
    have b2 := i4.near.part (by grind)
    have c2 := Rat.mul_le_mul_of_nonneg_left m2 (Rat.le_of_lt u_pos)
    have t2 : u * 105000000 + speck ≤ 10 := by decide +kernel
    have d := ab_le.1 (Rat.le_trans b2 (Rat.le_trans (add_le c2 Rat.le_refl) t2))
    rw [f0] at d
    constructor <;> grind
  · rw [within_near hd] at i4
    have a2 := (hS.plus a1).wide (Or.inr i4.near) (of_decide_eq_true F.err4)
    rwa [show ∀ x y z : Rat, x + y + (z - y) = x + z from fun x y z => by grind] at a2

theorem without_off {e : Nat → Nat → Est} {d D : Nat → Nat → Rat} (h : ∀ l < 5, ∀ j < 5, (e l j).Of (d l j) (D l j)) : ∀ l < 5, ∀ j < 5, (withoutFirst e l j).Of (without d l j) (without D l j) := by
  intro l hl j hj
  unfold withoutFirst without
  split
  · exact ⟨by decide +kernel, by decide +kernel⟩
  · have := h l hl j hj
    refine ⟨by rw [show ab (ab (D l j)) = ab (D l j) from ab_of_nonneg (ab_nonneg _)]; exact this.most, Rat.le_trans ?_ this.off⟩
    generalize d l j = x; generalize D l j = y
    unfold ab; split <;> split <;> split <;> grind

theorem factor_near {k : Rat} (h : all.float (100001 / 100000) k) : ab (k - 100001 / 100000) ≤ 1 / 1000000 :=
  Rat.le_trans (h.1.part (by decide +kernel)) (by decide +kernel)

/-- **The range of a whole block** -/
theorem block_has (hr : w.Ready tx tz tu tv) (hf : AxisFits w.k a) (ha : a < 5) (hc : c.InTile) (hv : (gameEst w.k a).Of v (w.cellExact a tx tz c)) (h : w.Fitted a tx tz tu tv c p ru rv)
    (hs : blockRange all (p.2.within ru rv) ru rv s) : s.Holds v := by
  obtain ⟨y, h1, k, h2, q, h3, r, h4, h5⟩ := hs
  obtain ⟨t1, t2, r1, r2⟩ := Fitted.reach hr hc h
  obtain ⟨C, C', S, S', c1, c2, e1, e2, P⟩ := fitAxis_off hr.ok hr.lines hr.block hf.poly hr.x hr.z hr.placed (by have := hc.1; omega) (by have := hc.2; omega) h.fit
  have K := factor_near h2
  have W := without_off c2
  have u0 : ab ru = ru := ab_of_nonneg (Rat.le_trans (ab_nonneg _) t1)
  have v0 : ab rv = rv := ab_of_nonneg (Rat.le_trans (ab_nonneg _) t2)
  have pos := powers_pos C' (Rat.le_trans (ab_nonneg _) t1) (Rat.le_trans (ab_nonneg _) t2)
  have first := (c2 0 (by omega) 0 (by omega))
  have g := small_game hr ha hv
  by_cases hfar : ru > 2 ∨ rv > 2
  · rw [within_far hfar] at h1 h4 h5
    have Y := poly_off (X := 4) (by rw [u0]; exact r1) (by rw [v0]; exact r2) W hf.block4 h1
    have y1 := Rat.le_trans Y.abs hf.block4Size
    have f1 : ab FAR ≤ 150000000 := by decide +kernel
    obtain ⟨z1, z2⟩ := side_low K h3 h4.near y1 f1 (n := (polyEst 4 (withoutFirst (roughEst w.k a))).e) (by have := ab_le.1 Y.off; grind) Y.e0
    have f2 : 3 * (u * ab FAR) + 1 / 2000 ≤ 50 := by decide +kernel
    have f3 : FAR = 100000000 := rfl
    have e0 : (polyEst 4 (withoutFirst (roughEst w.k a))).e ≤ 50000000 := by have := Y.m0; have := hf.block4Size; grind
    have r0 := ab_nonneg r
    have c0 := Rat.le_trans first.abs hf.rough4.first
    have y2 := (ab_le.1 Y.off).1
    refine bothSides_has h5 (D := 2000000) (B := 1000000 + 210000000) (by have := ab_sub (p.2.c 0 0) v; exact Rat.le_trans this (by grind)) (add_le c0 z2) (by decide +kernel) ?_
    have u1 := Rat.mul_nonneg (Rat.le_of_lt u_pos) r0
    have f4 : u * (1000000 + 210000000) + speck ≤ 100 := by decide +kernel
    rw [f3] at z1 f2
    grind
  · rw [within_near hfar] at h1 h4 h5
    rw [not_or, Rat.not_lt, Rat.not_lt] at hfar
    have Y := poly_off (X := 2) (by rw [u0]; exact hfar.1) (by rw [v0]; exact hfar.2) W hf.block2 h1
    have y1 := Rat.le_trans Y.abs hf.blockSize
    have er := Rat.le_trans e2.abs hf.errSize
    obtain ⟨z1, z2⟩ := side_low K h3 h4.near y1 (by grind) (n := (polyEst 2 (withoutFirst (roughEst w.k a))).e) (by have := ab_le.1 Y.off; grind) Y.e0
    have b := (P c hc rfl rfl (Rat.le_trans t1 hfar.1) (Rat.le_trans t2 hfar.2)).2
    have R := powers_range C' t1 t2
    have rest := cellSome_rest (c := c) (tx := tx) (tz := tz) hf hf.poly.order.2 (Nat.le_refl _)
    have sp := second_split (c := c) (tx := tx) (tz := tz) hf hf.poly.order.2 (Nat.le_refl _)
    have z : w.cellSome a (octaves (w.k.end a) (w.k.end a)) tx tz c = 0 := by unfold World.cellSome octaves; rw [Nat.sub_self]; rfl
    rw [z, Rat.add_zero] at sp
    rw [← sp] at b
    have B := hf.block
    unfold blockNeeded at B
    have e3 := e2.off
    have e4 := first.off
    have e5 := Y.off
    have e6 := hv.off
    have c0 := first.abs
    have m1 := Rat.mul_le_mul_of_nonneg_left e2.abs (Rat.le_of_lt u_pos)
    have m2 := Rat.mul_le_mul_of_nonneg_left c0 (Rat.le_of_lt u_pos)
    have tiny : speck ≤ 1 / 10000 := by decide +kernel
    -- the sum of the errors
    obtain ⟨l, i1, m, i2, rfl⟩ := h5
    have big := Rat.le_trans c0 hf.rough4.first
    have a1 := ab_sub (p.2.c 0 0) r; have a2 := ab_add (p.2.c 0 0) r
    have b1 := i1.part (by grind); have b2 := i2.near.part (by grind)
    have m3 := Rat.mul_le_mul_of_nonneg_left a1 (Rat.le_of_lt u_pos); have m4 := Rat.mul_le_mul_of_nonneg_left a2 (Rat.le_of_lt u_pos)
    rw [Rat.mul_add] at m3 m4
    have split : u * ((roughEst w.k a 0 0).m + (roughEst w.k a 0 0).e + 3 * ((err1 w.k a).m + (err1 w.k a).e)) = u * ((roughEst w.k a 0 0).m + (roughEst w.k a 0 0).e) + 3 * (u * ((err1 w.k a).m + (err1 w.k a).e)) := by grind
    rw [split] at B
    have T : ab (p.2.c 0 0 - v) ≤ (gameEst w.k a).e + (S' + roughOff w.k a) + w.k.rest a (w.k.end a) + powers (without C') ru rv + (roughEst w.k a 0 0).e := by
      clear split a1 a2 z sp h1 h2 h3 h4 i1 i2 c1 c2 e1 e2 P W u0 v0 K t1 t2 r1 r2 big y1 er c0 B b1 b2 m1 m2 m3 m4 z1 z2 e3 e5 tiny
      rw [ab_le] at *
      constructor <;> grind
    have low : (gameEst w.k a).e + (S' + roughOff w.k a) + w.k.rest a (w.k.end a) + powers (without C') ru rv + (roughEst w.k a 0 0).e + u * ab (p.2.c 0 0) + speck ≤ r - u * ab r := by
      clear T split a1 a2 z sp h1 h2 h3 h4 i1 i2 c1 c2 e1 e2 P W u0 v0 K t1 t2 r1 r2 big y1 er c0 b1 b2 m3 m4 z2 e4 e6 R rest b hv
      have e3 := (ab_le.1 e3).1; have e5 := (ab_le.1 e5).1
      grind
    have most : ∀ {x y : Rat}, ab (y - x) ≤ u * ab x + speck → ab x ≤ 300000000 → ab y ≤ 400000000 := fun {x y} hy hx => by
      have d := ab_via y x 0
      rw [show ∀ y : Rat, y - 0 = y from fun y => by grind, show ∀ y : Rat, y - 0 = y from fun y => by grind] at d
      have := Rat.mul_le_mul_of_nonneg_left hx (Rat.le_of_lt u_pos)
      have : u * 300000000 + speck ≤ 1000 := by decide +kernel
      grind
    refine ⟨?_, most b1 (by grind), most b2 (by grind)⟩
    have T := ab_le.1 T; have b1 := ab_le.1 b1; have b2 := ab_le.1 b2
    constructor <;> dsimp only <;> grind
end
end MeasureProof
