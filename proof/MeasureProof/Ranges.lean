import MeasureProof.BlockFit
import MeasureProof.Tile

/-! # The ranges of the climate values -/

namespace MeasureProof

section
variable {m : Type → Type} [Monad m] (A : Arith m)

/-- a polynomial, `co`, and how far it can be off, `err` -/
structure Piece where
  c : Nat → Nat → Rat
  e : Rat

/-- `fit_nodes` for a block and the octaves `l`, before the results are added to others: `cz`, and `ex + ez` -/
def World.fitNodes (w : World) (a h : Nat) (l : List Nat) (tx tz : Int) (bx bz : Nat) : m Piece := do
  let g ← w.nodes5 A a h l tx tz bx bz
  let c ← fitCo A (4 / h) g
  let ex ← w.offSum A a h l (fun i => (w.oct a i).a) tx bx
  let ez ← w.offSum A a h l (fun i => (w.oct a i).c) tz bz
  return ⟨c, ← A.add ex ez⟩

/-- `fit_axis` for a block: number `a` and number `a + ALL` -/
def World.fitAxis (w : World) (a : Nat) (tx tz : Int) (bx bz : Nat) : m (Piece × Piece) := do
  let p ← w.fitNodes A a (w.k.h a) (octaves 0 (w.k.coarse a)).reverse tx tz bx bz
  let e ← A.add p.e (w.k.slack0 a)
  if w.k.coarse a < w.k.end a then
    let q ← w.fitNodes A a 4 (octaves (w.k.coarse a) (w.k.end a)).reverse tx tz bx bz
    let c ← fivefold fun l => fiveNumbers fun k => A.add (q.c l k) (p.c l k)
    let f ← A.add q.e (← A.add e (← A.sub (w.k.slack1 a) (w.k.slack0 a)))
    return (⟨p.c, e⟩, ⟨c, ← A.add f (w.k.rest a (w.k.end a))⟩)
  else
    return (⟨p.c, e⟩, ⟨p.c, ← A.add e (w.k.rest a (w.k.end a))⟩)

/-- `x - e` and `x + e` -/
def bothSides (x e : Rat) : m Span := do return ⟨← A.sub x e, ← A.add x e⟩

/-- `find_range` for a block. `ru` and `rv` are the most that `tu` and `tv` are in it -/
def blockRange (p : Piece) (ru rv : Rat) : m Span := do
  let y ← poly A (fun l k => if l + k = 0 then 0 else ab (p.c l k)) ru rv
  let y ← A.add (← A.mul y (← A.float (100001 / 100000))) p.e
  bothSides A (p.c 0 0) y

/-- the ranges for a cell: a polynomial alone -/
def polyRange (p : Piece) (tu tv : Rat) : m Span := do bothSides A (← poly A p.c tu tv) p.e
/-- a polynomial and more octaves, that are `v` together -/
def coarseRange (p : Piece) (tu tv v : Rat) : m Span := do bothSides A (← A.add (← poly A p.c tu tv) v) p.e
/-- the same for the second polynomial when some of the octaves after `end` are still missing, in `cell_states` and in `cell_depths`. `r0` and `r1` are `rest` before and after -/
def stepRange (p : Piece) (r0 r1 tu tv v : Rat) : m Span := do
  let y ← A.add (← poly A p.c tu tv) v
  bothSides A y (← A.add (← A.sub p.e r0) r1)
def finerRange (p : Piece) (r0 r1 tu tv v : Rat) : m Span := do
  let y ← A.add (← poly A p.c tu tv) v
  bothSides A y (← A.add p.e (← A.sub r1 r0))
end

/-! ## What the errors add up to -/

/-- the most that the sum of some octaves can be, with 1 for the errors, and those -/
def valMost (o : Nat → Pitch) (l : List Nat) : Rat := lsum (fun i => amp o i * perlinMax) l + 1
def valOff (k : Consts) (o : Nat → Pitch) (l : List Nat) : Rat := sumOff (valMost o l) (fun i => amp o i * cellOff k (freq o i)) l
def valEst (k : Consts) (o : Nat → Pitch) (l : List Nat) : Est := ⟨valMost o l, valOff k o l⟩

section
variable (k : Consts) (a : Nat)

/-- the octaves in both polynomials, and the others -/
def Consts.lows : List Nat := (octaves 0 (k.coarse a)).reverse
def Consts.mids : List Nat := (octaves (k.coarse a) (k.end a)).reverse
def Consts.tops : List Nat := (octaves (k.end a) (2 * k.n a)).reverse

/-- the coefficients of both polynomials -/
def coarseEst : Nat → Nat → Est := partEst (k.oct a) (k.h a) (k.lows a)
def roughEst : Nat → Nat → Est := if k.coarse a < k.end a then fun l j => ((partEst (k.oct a) 4 (k.mids a) l j).plus (coarseEst k a l j)).round else coarseEst k a

/-- `err` for both. Without rounding these are what `ex` and `ez` are together, and `slack` and `rest` -/
def err0 : Est := (((Est.just (2 * tableMost (k.oct a) (k.h a) (k.lows a))).round).plus (Est.just (k.slack0 a))).round
def errMid1 : Est := (Est.just (ab (k.slack1 a - k.slack0 a))).round
def errMid2 : Est := ((err0 k a).plus (errMid1 k a)).round
def errMid3 : Est := ((Est.just (2 * tableMost (k.oct a) 4 (k.mids a))).round.plus (errMid2 k a)).round
def err1 : Est := ((if k.coarse a < k.end a then errMid3 k a else err0 k a).plus (Est.just (k.rest a (k.end a)))).round
/-- `slack` for the second polynomial -/
def Consts.slack (k : Consts) (a : Nat) : Rat := if k.coarse a < k.end a then k.slack1 a else k.slack0 a
/-- the same in `cell_states` and `cell_depths`, when the octaves up to number `q` are added -/
def errMid4 : Est := ((err1 k a).plus (Est.just (k.rest a (k.end a)))).round
def errStep (q : Nat) : Est := ((errMid4 k a).plus (Est.just (k.rest a q))).round

/-- how far the polynomials are from the exact numbers, without the part from the table -/
def coarseOff : Rat := partOff (k.oct a) (k.h a) (k.lows a) (blockEst k).e
def roughOff : Rat := coarseOff k a + if k.coarse a < k.end a then partOff (k.oct a) 4 (k.mids a) (blockEst k).e else 0

/-- what a range needs: `x` is the middle, `e` what is on both sides, `off` how far the polynomials are off without rounding -/
def needed (x e : Est) (off : Rat) : Rat := (gameEst k a).e + off + x.e + (u * (x.m + x.e + (e.m + e.e)) + speck) + e.e
end

/-! ## What is checked about the numbers -/

def valFits (o : Nat → Pitch) (k : Consts) (l : List Nat) : Bool :=
  l.all (fun i => decide (1 / 2 ≤ amp o i) && decide (amp o i ≤ 10000) && decide (0 ≤ freq o i) && decide (freq o i ≤ 1)) && decide (valOff k o l ≤ 1) && decide (valMost o l ≤ 1048576)
structure ValFits (o : Nat → Pitch) (k : Consts) (l : List Nat) : Prop where
  scale : ∀ i ∈ l, Scale (amp o i)
  freq : ∀ i ∈ l, 0 ≤ freq o i ∧ freq o i ≤ 1
  off : valOff k o l ≤ 1
  most : valMost o l ≤ 1048576
theorem valFits_spec {o : Nat → Pitch} {k : Consts} {l : List Nat} (h : valFits o k l = true) : ValFits o k l := by
  unfold valFits at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨fun i hi => ⟨(h.1.1 i hi).1.1.1, (h.1.1 i hi).1.1.2⟩, fun i hi => ⟨(h.1.1 i hi).1.2, (h.1.1 i hi).2⟩, h.1.2, h.2⟩

theorem lsum_reverse (f : Nat → Rat) (l : List Nat) : lsum f l.reverse = lsum f l := lsum_perm l.reverse_perm

section
variable {w : World} {a : Nat} {tx tz : Int}

/-! ## The place of a cell -/

/-- `lo` is the lowest `t` of some cells in the block of `c`, with `c` one of them -/
def Lowest (t : Cell → Rat) (c : Cell) (lo : Rat) : Prop := lo ≤ t c ∧ ∃ d : Cell, d.InTile ∧ d.block = c.block ∧ lo = t d

/-- what `place` finds for a tile: `s->tu` and `s->tv`, the places of the cells in their blocks -/
structure World.Placed (w : World) (tx tz : Int) (tu tv : Cell → Rat) : Prop where
  tu : ∀ c, c.InTile → ∃ s, w.su tx tz c.1 c.2 s ∧ inBlock all (c.1 % 8) s (tu c)
  tv : ∀ c, c.InTile → ∃ s, w.sv tx tz c.1 c.2 s ∧ inBlock all (c.2 % 8) s (tv c)

/-- what the places in `block_poly_off` are -/
theorem cell_split (t : Int) (i : Nat) (S : Rat) : ((64 * t + (8 * (i / 8) + i % 8 : Nat) : Int) : Rat) + S = (cx t i : Int) + S := by rw [Nat.div_add_mod]; rfl

/-- one octave after the other for a cell, the last one in the list first -/
def World.cellSum (w : World) (a : Nat) (l : List Nat) (tx tz : Int) (tu tv : Cell → Rat) (c : Cell) : Can Rat :=
  sumOver all (fun o r => ∃ lou lov, Lowest tu c lou ∧ Lowest tv c lov ∧
    octaveAt all (amp (w.k.oct a) o) (freq (w.k.oct a) o) (w.oct a o) (tile0 tx) (tile0 tz) (c.1 / 8) (c.2 / 8) lou lov (tu c) (tv c) r) l

/-- the exact climate value of a cell, from some of the octaves -/
def World.cellSome (w : World) (a : Nat) (l : List Nat) (tx tz : Int) (c : Cell) : Rat := w.some a l (w.placeX (cx tx c.1) (cx tz c.2)) (w.placeZ (cx tx c.1) (cx tz c.2))

variable {tu tv : Cell → Rat}

theorem placed_off (hw : w.Ok) (hf : LinesFit w.k.shift w.k.ns shiftMost reach) (hk : (blockEst w.k).m + (blockEst w.k).e ≤ 4) (hx : Close tx) (hz : Close tz) (h : w.Placed tx tz tu tv) {c : Cell} (hc : c.InTile) :
    (blockEst w.k).Of (tu c) (((c.1 % 8 : Nat) - 7 / 2 + w.shiftX (cx tx c.1) (cx tz c.2)) / 4) ∧ (blockEst w.k).Of (tv c) (((c.2 % 8 : Nat) - 7 / 2 + w.shiftZ (cx tx c.1) (cx tz c.2)) / 4) := by
  obtain ⟨s, h1, h2⟩ := h.tu c hc
  obtain ⟨t, h3, h4⟩ := h.tv c hc
  have S := shift_ours hw hf hx hz hc.1 hc.2
  exact ⟨inBlock_off (Nat.mod_lt _ (by decide)) (S.1 h1) (by grind) h2, inBlock_off (Nat.mod_lt _ (by decide)) (S.2 h3) (by grind) h4⟩

/-- **The octaves that are calculated for a cell** -/
theorem cellSum_off (hw : w.Ok) (hf : LinesFit w.k.shift w.k.ns shiftMost reach) (hk : (blockEst w.k).m + (blockEst w.k).e ≤ 4) (hx : Close tx) (hz : Close tz) (h : w.Placed tx tz tu tv) {c : Cell} (hc : c.InTile)
    {l l' : List Nat} (hl : l.Perm l') (hv : ValFits (w.k.oct a) w.k l') {v : Rat} (h1 : w.cellSum a l tx tz tu tv c v) : (valEst w.k (w.k.oct a) l').Of v (w.cellSome a l' tx tz c) := by
  have P := fun {c : Cell} (hc : c.InTile) => placed_off hw hf hk hx hz h hc
  have pos : ∀ i ∈ l', 0 ≤ amp (w.k.oct a) i := fun i hi => Rat.le_of_lt (hv.scale i hi).pos
  have most : ∀ (i : Nat) (X Z : Rat), i ∈ l' → ab (amp (w.k.oct a) i * (w.oct a i).exact (freq (w.k.oct a) i) X Z) ≤ amp (w.k.oct a) i * perlinMax := fun i X Z hi => by
    rw [ab_mul_nonneg (pos i hi)]; exact Rat.mul_le_mul_of_nonneg_left (field_le (w.oct a i).field_two _ _ _) (pos i hi)
  have m0 : 0 ≤ lsum (fun i => amp (w.k.oct a) i * perlinMax) l' := lsum_nonneg fun i hi => Rat.mul_nonneg (pos i hi) (by decide +kernel)
  have hv1 := hv.off
  have low : ∀ {t : Cell → Rat} {i : Cell → Nat} {S : Cell → Rat} {lo : Rat}, (∀ d : Cell, d.InTile → (blockEst w.k).Of (t d) (((i d : Nat) - 7 / 2 + S d) / 4)) → Lowest t c lo → Placed w.k (i c) (S c) lo (t c) := by
    intro t i S lo ht ⟨h1, d, h2, _, h4⟩
    exact ⟨ht c hc, h1, by rw [h4]; exact (ht d h2).abs⟩
  constructor
  · refine Rat.le_trans (Rat.le_trans (ab_lsum _ _) (lsum_le fun i hi => most i _ _ hi)) ?_
    unfold valEst valMost; dsimp only; grind
  · unfold valEst World.cellSome World.some valOff at *
    dsimp only at *
    rw [← lsum_perm hl, ← sumOff_perm hl]
    refine sumOver_off (mm := fun i => amp (w.k.oct a) i * perlinMax) hv.most (by unfold valMost; grind) (fun i hi v hi' => ?_) (fun i hi => most i _ _ (hl.mem_iff.1 hi)) (fun i hi => ?_)
      (by rw [lsum_perm hl, sumOff_perm hl]; unfold valMost at *; grind) h1
    · have hi := hl.mem_iff.1 hi
      obtain ⟨lou, lov, h2, h3, h4⟩ := hi'
      have := octave_ours (hw.oct a i) (hv.scale i hi) (hv.freq i hi).1 (hv.freq i hi).2 (by grind) hx hz (by have := hc.1; omega) (by have := hc.2; omega)
        (low (i := fun d => d.1 % 8) (fun d hd => (P hd).1) h2) (low (i := fun d => d.2 % 8) (fun d hd => (P hd).2) h3) h4
      rw [cell_split, cell_split] at this
      exact this
    · have hi := hl.mem_iff.1 hi
      have f := hv.freq i hi
      have b := (P hc).1
      have c1 : 0 ≤ splitOff (freq (w.k.oct a) i) reach := by
        unfold splitOff; have := Rat.mul_nonneg (show 0 ≤ reach by decide +kernel) f.1; exact Rat.mul_nonneg (by grind) (Rat.le_of_lt u2_pos)
      have c2 : 0 ≤ alongOff (freq (w.k.oct a) i) ((blockEst w.k).m + (blockEst w.k).e) (blockEst w.k).e (splitOff (freq (w.k.oct a) i) reach) := by
        have b0 := b.e0; have m0 := b.m0
        unfold alongOff
        have := Rat.mul_nonneg f.1 b0; have := Rat.mul_nonneg f.1 (show 0 ≤ (blockEst w.k).m + (blockEst w.k).e by grind)
        have := Rat.mul_nonneg (show 0 ≤ 20 * (freq (w.k.oct a) i * ((blockEst w.k).m + (blockEst w.k).e)) + 21 / 10 by grind) (Rat.le_of_lt u_pos)
        have : 0 ≤ 20 * speck := by decide +kernel
        grind
      have c3 : 0 ≤ cellMost * u ∧ 0 ≤ 17 / 2 * (2 * u2) := by decide +kernel
      refine Rat.mul_nonneg (pos i hi) ?_
      unfold cellOff; grind

/-! ## The polynomials of a block -/

theorem just_same {x B : Rat} (h : ab x ≤ B) : (Est.just B).Of x x := Est.Of.just h

theorem fitNodes_off (hw : w.Ok) {h : Nat} {l : List Nat} (hf : PartFits (w.k.oct a) h l) (hl : l.Nodup) (hx : Close tx) (hz : Close tz) {bx bz : Nat} (hbx : bx < 8) (hbz : bz < 8) {p : Piece}
    (hp : w.fitNodes all a h l tx tz bx bz p) :
    ∃ C S, (∀ q < 5, ∀ k < 5, (partEst (w.k.oct a) h l q k).Of (p.c q k) (C q k)) ∧ ab S ≤ 2 * tableMost (w.k.oct a) h l ∧ (Est.just (2 * tableMost (w.k.oct a) h l)).round.Of p.e S ∧
      ∀ (i j : Nat) (S1 S2 tu tv e : Rat), ab tu ≤ 2 → ab tv ≤ 2 → ab (tu - (i - 7 / 2 + S1) / 4) ≤ e → ab (tv - (j - 7 / 2 + S2) / 4) ≤ e →
      ab (powers C tu tv - w.some a l (((64 * tx + (8 * bx + i : Nat) : Int) : Rat) + S1) (((64 * tz + (8 * bz + j : Nat) : Int) : Rat) + S2)) ≤ S + partOff (w.k.oct a) h l e := by
  obtain ⟨g, h1, c, h2, ex, h3, ez, h4, e, h5, rfl⟩ := hp
  obtain ⟨C, h6, h7⟩ := block_poly_off hw hf hl hx hz hbx hbz h1 h2 h3 h4
  obtain ⟨_, _, _, b1⟩ := table_sum hf hl hx hbx (fun i => (hw.oct a i).a) h3
  obtain ⟨_, _, _, b2⟩ := table_sum hf hl hz hbz (fun i => (hw.oct a i).c) h4
  have b3 : ab (ex + ez) ≤ 2 * tableMost (w.k.oct a) h l := by have := ab_add ex ez; grind
  have := hf.tableMost
  exact ⟨C, ex + ez, h6, b3, (just_same b3).wide (Or.inr h5.near) (by unfold Est.just; dsimp only; grind), h7⟩

def errFits (k : Consts) (a : Nat) : Bool :=
  ((Est.just (2 * tableMost (k.oct a) (k.h a) (k.lows a))).round.plus (Est.just (k.slack0 a))).fits && (Est.just (ab (k.slack1 a - k.slack0 a))).fits && ((err0 k a).plus (errMid1 k a)).fits &&
  ((Est.just (2 * tableMost (k.oct a) 4 (k.mids a))).round.plus (errMid2 k a)).fits && ((if k.coarse a < k.end a then errMid3 k a else err0 k a).plus (Est.just (k.rest a (k.end a)))).fits &&
  decide (0 ≤ k.slack0 a) && decide (0 ≤ k.rest a (k.end a)) && decide (k.coarse a ≤ k.end a) && decide (k.end a ≤ 2 * k.n a)

/-- all about the polynomials -/
structure PolyFits (k : Consts) (a : Nat) : Prop where
  lows : PartFits (k.oct a) (k.h a) (k.lows a)
  mids : k.coarse a < k.end a → PartFits (k.oct a) 4 (k.mids a)
  sums : k.coarse a < k.end a → ∀ l < 5, ∀ j < 5, ((partEst (k.oct a) 4 (k.mids a) l j).plus (coarseEst k a l j)).fits = true
  err : errFits k a = true

theorem PolyFits.order {k : Consts} (h : PolyFits k a) : k.coarse a ≤ k.end a ∧ k.end a ≤ 2 * k.n a := by
  have := h.err; unfold errFits at this; simp only [Bool.and_eq_true, decide_eq_true_eq] at this; exact ⟨this.1.2, this.2⟩

theorem octaves_nodup (a b : Nat) : (octaves a b).reverse.Nodup := (List.reverse_perm _).nodup_iff.2 List.nodup_range'

theorem powers_add (C D : Nat → Nat → Rat) (x z : Rat) : powers (fun l k => C l k + D l k) x z = powers C x z + powers D x z := by
  unfold powers
  rw [← sum_add]
  refine sum_congr fun l _ => ?_
  rw [← Rat.add_mul, ← sum_add]
  congr 1
  exact sum_congr fun k _ => by grind

/-- what `block_poly_off` says, for a cell of the tile -/
theorem cell_poly (hw : w.Ok) (hf : LinesFit w.k.shift w.k.ns shiftMost reach) (hk : (blockEst w.k).m + (blockEst w.k).e ≤ 4) (hx : Close tx) (hz : Close tz) (h : w.Placed tx tz tu tv) {bx bz : Nat} {l : List Nat}
    {C : Nat → Nat → Rat} {S : Rat} {P : Nat} (H : ∀ (i j : Nat) (S1 S2 tu tv e : Rat), ab tu ≤ 2 → ab tv ≤ 2 → ab (tu - (i - 7 / 2 + S1) / 4) ≤ e → ab (tv - (j - 7 / 2 + S2) / 4) ≤ e →
      ab (powers C tu tv - w.some a l (((64 * tx + (8 * bx + i : Nat) : Int) : Rat) + S1) (((64 * tz + (8 * bz + j : Nat) : Int) : Rat) + S2)) ≤ S + partOff (w.k.oct a) P l e)
    {c : Cell} (hc : c.InTile) (hbx : c.1 / 8 = bx) (hbz : c.2 / 8 = bz) (h1 : ab (tu c) ≤ 2) (h2 : ab (tv c) ≤ 2) :
    ab (powers C (tu c) (tv c) - w.cellSome a l tx tz c) ≤ S + partOff (w.k.oct a) P l (blockEst w.k).e := by
  obtain ⟨p1, p2⟩ := placed_off hw hf hk hx hz h hc
  have := H _ _ _ _ _ _ _ h1 h2 p1.off p2.off
  rw [← hbx, ← hbz, cell_split, cell_split] at this
  exact this

/-- **The polynomials of a block and their errors**. `S` and `S'` are what `ex` and `ez` are together, for the first ones and for both -/
theorem fitAxis_off (hw : w.Ok) (hl : LinesFit w.k.shift w.k.ns shiftMost reach) (hk : (blockEst w.k).m + (blockEst w.k).e ≤ 4) (hf : PolyFits w.k a) (hx : Close tx) (hz : Close tz) (h : w.Placed tx tz tu tv)
    {bx bz : Nat} (hbx : bx < 8) (hbz : bz < 8) {p : Piece × Piece} (hp : w.fitAxis all a tx tz bx bz p) :
    ∃ C C' S S', (∀ q < 5, ∀ j < 5, (coarseEst w.k a q j).Of (p.1.c q j) (C q j)) ∧ (∀ q < 5, ∀ j < 5, (roughEst w.k a q j).Of (p.2.c q j) (C' q j)) ∧
      (err0 w.k a).Of p.1.e (S + w.k.slack0 a) ∧ (err1 w.k a).Of p.2.e (S' + w.k.slack a + w.k.rest a (w.k.end a)) ∧
      ∀ c : Cell, c.InTile → c.1 / 8 = bx → c.2 / 8 = bz → ab (tu c) ≤ 2 → ab (tv c) ≤ 2 → ab (powers C (tu c) (tv c) - w.cellSome a (w.k.lows a) tx tz c) ≤ S + coarseOff w.k a ∧
        ab (powers C' (tu c) (tv c) - (w.cellSome a (w.k.lows a) tx tz c + w.cellSome a (w.k.mids a) tx tz c)) ≤ S' + roughOff w.k a := by
  obtain ⟨p0, h1, e, h2, h3⟩ := hp
  obtain ⟨C, S, c1, c2, c3, c4⟩ := fitNodes_off hw hf.lows (octaves_nodup _ _) hx hz hbx hbz h1
  have he := hf.err
  unfold errFits at he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, e5⟩, e6⟩, e7⟩, e8⟩, e9⟩ := he
  have E0 : (err0 w.k a).Of e (S + w.k.slack0 a) := (c3.plus (just_same (by rw [ab_of_nonneg e6]; exact Rat.le_refl))).wide (Or.inr h2.near) (of_decide_eq_true e1)
  have R := just_same (x := w.k.rest a (w.k.end a)) (by rw [ab_of_nonneg e7]; exact Rat.le_refl)
  have low : ∀ c : Cell, c.InTile → c.1 / 8 = bx → c.2 / 8 = bz → ab (tu c) ≤ 2 → ab (tv c) ≤ 2 → ab (powers C (tu c) (tv c) - w.cellSome a (w.k.lows a) tx tz c) ≤ S + coarseOff w.k a :=
    fun c hc b1 b2 t1 t2 => cell_poly hw hl hk hx hz h c4 hc b1 b2 t1 t2
  by_cases hm : w.k.coarse a < w.k.end a
  · rw [ite_eq_left hm] at h3 e5
    obtain ⟨q, i1, c', i2, f1, i3, f2, i4, f3, i5, r, i6, rfl⟩ := h3
    obtain ⟨D, T, d1, d2, d3, d4⟩ := fitNodes_off hw (hf.mids hm) (octaves_nodup _ _) hx hz hbx hbz i1
    have M1 : (errMid1 w.k a).Of f1 (w.k.slack1 a - w.k.slack0 a) := (just_same (Rat.le_refl)).wide (Or.inr i3) (of_decide_eq_true e2)
    have M2 : (errMid2 w.k a).Of f2 (S + w.k.slack0 a + (w.k.slack1 a - w.k.slack0 a)) := (E0.plus M1).wide (Or.inr i4.near) (of_decide_eq_true e3)
    have M3 : (errMid3 w.k a).Of f3 (T + (S + w.k.slack0 a + (w.k.slack1 a - w.k.slack0 a))) := (d3.plus M2).wide (Or.inr i5.near) (of_decide_eq_true e4)
    have M4 : (err1 w.k a).Of r (T + (S + w.k.slack0 a + (w.k.slack1 a - w.k.slack0 a)) + w.k.rest a (w.k.end a)) := by
      unfold err1; rw [ite_eq_left hm]; exact (M3.plus R).wide (Or.inr i6.near) (of_decide_eq_true e5)
    refine ⟨C, fun l j => D l j + C l j, S, T + S, c1, fun l hl' j hj => ?_, E0, ?_, fun c hc b1 b2 t1 t2 => ⟨low c hc b1 b2 t1 t2, ?_⟩⟩
    · unfold roughEst; rw [ite_eq_left hm]
      exact ((d1 l hl' j hj).plus (c1 l hl' j hj)).wide (Or.inr (fiveNumbers_spec (fivefold_spec i2 l hl') j hj).near) (of_decide_eq_true (hf.sums hm l hl' j hj))
    · unfold Consts.slack; rw [ite_eq_left hm]
      rwa [show T + (S + w.k.slack0 a + (w.k.slack1 a - w.k.slack0 a)) + w.k.rest a (w.k.end a) = T + S + w.k.slack1 a + w.k.rest a (w.k.end a) by grind] at M4
    · have a1 := low c hc b1 b2 t1 t2
      have a2 := cell_poly hw hl hk hx hz h d4 hc b1 b2 t1 t2
      rw [powers_add]
      have a3 := ab_add (powers C (tu c) (tv c) - w.cellSome a (w.k.lows a) tx tz c) (powers D (tu c) (tv c) - w.cellSome a (w.k.mids a) tx tz c)
      rw [show ∀ x y z t : Rat, x - y + (z - t) = z + x - (y + t) from fun x y z t => by grind] at a3
      unfold roughOff; rw [ite_eq_left hm]
      unfold Consts.mids at a2 a3 ⊢
      grind
  · rw [ite_eq_right hm] at h3 e5
    obtain ⟨r, i6, rfl⟩ := h3
    have none : w.k.mids a = [] := by unfold Consts.mids octaves; rw [show w.k.end a - w.k.coarse a = 0 by omega]; rfl
    refine ⟨C, C, S, S, c1, ?_, E0, ?_, fun c hc b1 b2 t1 t2 => ⟨low c hc b1 b2 t1 t2, ?_⟩⟩
    · unfold roughEst; rw [ite_eq_right hm]; exact c1
    · unfold err1 Consts.slack; rw [ite_eq_right hm, ite_eq_right hm]; exact (E0.plus R).wide (Or.inr i6.near) (of_decide_eq_true e5)
    · unfold roughOff; rw [ite_eq_right hm, none]
      show ab (_ - (_ + 0)) ≤ _
      rw [Rat.add_zero, Rat.add_zero]; exact low c hc b1 b2 t1 t2
end

/-! ## Ranges -/

/-- `v` is in the range, and the range isn't too large for `find_depth` -/
structure Span.Holds (s : Span) (v : Rat) : Prop where
  has : s.has v
  most : ab s.lo ≤ 400000000 ∧ ab s.hi ≤ 400000000

theorem bothSides_has {x e v D B : Rat} {s : Span} (h : bothSides all x e s) (hx : ab (x - v) ≤ D) (hb : ab x + ab e ≤ B) (B1 : B ≤ 300000000) (hD : D + (u * B + speck) ≤ e) : s.Holds v := by
  obtain ⟨l, h1, r, h2, rfl⟩ := h
  have a1 := ab_sub x e; have a2 := ab_add x e
  have b1 := h1.part (by grind); have b2 := h2.near.part (by grind)
  have c1 := Rat.mul_le_mul_of_nonneg_left (show ab (x - e) ≤ B by grind) (Rat.le_of_lt u_pos)
  have c2 := Rat.mul_le_mul_of_nonneg_left (show ab (x + e) ≤ B by grind) (Rat.le_of_lt u_pos)
  have c3 : u * B + speck ≤ 1000 := Rat.le_trans (Rat.add_le_add_right.2 (Rat.mul_le_mul_of_nonneg_left B1 (Rat.le_of_lt u_pos))) (by decide +kernel)
  have d1 := ab_via l (x - e) 0; have d2 := ab_via r (x + e) 0
  rw [show ∀ y : Rat, y - 0 = y from fun y => by grind, show ∀ y : Rat, y - 0 = y from fun y => by grind] at d1 d2
  refine ⟨?_, by dsimp only; grind, by dsimp only; grind⟩
  rw [ab_le] at hx b1 b2
  constructor <;> dsimp only <;> grind

/-- **A range is wide enough**: `x` is its middle and should be `X`. That is `S + off` away from the exact value `V` at most, but for `t`, that isn't over `r`. And `e` is what is on both sides -/
theorem has_of {k : Consts} {a : Nat} {xE eE : Est} {x X e S V v t r slk off : Rat} {s : Span} (h : bothSides all x e s) (hx : xE.Of x X) (hX : ab (X - (V - t)) ≤ S + off) (ht : ab t ≤ r) (he : eE.Of e (S + slk + r))
    (hv : (gameEst k a).Of v V) (hn : needed k a xE eE off ≤ slk) (hB : xE.m + xE.e + (eE.m + eE.e) ≤ 300000000) : s.Holds v := by
  have b1 := hx.abs; have b2 := he.abs
  refine bothSides_has h (D := xE.e + S + off + r + (gameEst k a).e) ?_ (add_le b1 b2) hB ?_
  · have c1 := hx.off; have c2 := hv.off
    rw [ab_le] at c1 c2 hX ht ⊢; constructor <;> grind
  · have c3 := ab_le.1 he.off; unfold needed at hn; grind

end MeasureProof
