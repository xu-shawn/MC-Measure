import MeasureProof.Air

/-! # The measurement is right

`measure_right` is about the whole program, from the noises of the world to the number that comes out. Here is what a tile's ranges are (`World.Made`), and
why each of them has the climate from cubiomes in it. -/

namespace MeasureProof

/-- what cubiomes calculates for the cells of the world at height `y`: `g.value` are the climate values times 10000, before they are rounded towards 0, and `g.depth`
is the depth after that. (`sampleClimate264`, and `sampleClimateOne264` for a single value) -/
def World.Shows (w : World) (y : Int) (g : Climate) : Prop :=
  ∀ x z : Int, ab x ≤ reach → ab z ≤ reach → ∃ (p : Rat × Rat) (f : Nat → Rat) (d : Rat), w.gamePlace x z p ∧
    (∀ a < 5, w.gameFloat a p (f a) ∧ all.mul (f a) 10000 (g.value a x z) ∧ IsSingle (g.value a x z)) ∧ gameDepth all (f C) (f E) (f W) y d ∧ g.depth x z = trunc d

/-- what a tile has before it has ranges: where its cells are in their blocks (`tu` and `tv`), and two polynomials for each climate value and block -/
structure Work where
  tu : Cell → Rat
  tv : Cell → Rat
  fit : Nat → Nat → Piece × Piece

/-- `ru` and `rv` -/
def Work.ru (k : Work) (b : Nat) : Rat := blockMost k.tu b
def Work.rv (k : Work) (b : Nat) : Rat := blockMost k.tv b

/-- the ways to find a range of climate value `a` for a cell. The octaves in `l` are added up in any order -/
inductive World.Found (w : World) (k : Work) (tx tz : Int) (a : Nat) (c : Cell) : Span → Prop
  /-- the second polynomial, with all coarse octaves -/
  | rough {s : Span} : polyRange all ((k.fit a c.block).2.within (k.ru c.block) (k.rv c.block)) (k.tu c) (k.tv c) s → w.Found k tx tz a c s
  /-- the first one, and all other octaves -/
  | coarse {l : List Nat} {x : Rat} {s : Span} : l.Perm (octaves (w.k.coarse a) (2 * w.k.n a)) → w.cellSum a l tx tz k.tu k.tv c x →
      coarseRange all ((k.fit a c.block).1.within (k.ru c.block) (k.rv c.block)) (k.tu c) (k.tv c) x s → w.Found k tx tz a c s
  /-- all octaves -/
  | full {l : List Nat} {x : Rat} {s : Span} : l.Perm (octaves 0 (2 * w.k.n a)) → w.cellSum a l tx tz k.tu k.tv c x → bothSides all x (w.k.near a) s → w.Found k tx tz a c s
  /-- the second one and the octaves up to `q`, in `cell_states` -/
  | step {q : Nat} {l : List Nat} {x : Rat} {s : Span} : w.k.end a ≤ q → q ≤ 2 * w.k.n a → l.Perm (octaves (w.k.end a) q) → w.cellSum a l tx tz k.tu k.tv c x →
      stepRange all ((k.fit a c.block).2.within (k.ru c.block) (k.rv c.block)) (w.k.rest a (w.k.end a)) (w.k.rest a q) (k.tu c) (k.tv c) x s → w.Found k tx tz a c s
  /-- and in `cell_depths` -/
  | finer {q : Nat} {l : List Nat} {x : Rat} {s : Span} : w.k.end a ≤ q → q ≤ 2 * w.k.n a → l.Perm (octaves (w.k.end a) q) → w.cellSum a l tx tz k.tu k.tv c x →
      finerRange all ((k.fit a c.block).2.within (k.ru c.block) (k.rv c.block)) (w.k.rest a (w.k.end a)) (w.k.rest a q) (k.tu c) (k.tv c) x s → w.Found k tx tz a c s

/-- `s` comes from `find_depth` for a vector that has `x` in one of its lanes. The others can have anything -/
def FromDepth (d0 : Rat) (x : Nat → Span) (s : Span) : Prop :=
  ∃ (n i : Nat) (y : Nat → Nat → Span) (l : List Span), i < n ∧ findDepth all d0 n y l ∧ (∀ a, C ≤ a → a < 5 → y i a = x a) ∧ s = l.getD i ⟨0, 0⟩

/-- **How the ranges of a tile are made**. `d0` is the depth that `target_init` starts with -/
structure World.Made (w : World) (k : Work) (d0 : Rat) (tx tz : Int) (r : Views) : Prop where
  placed : w.Placed tx tz k.tu k.tv
  fit : ∀ a < 5, ∀ b < 64, w.fitAxis all a tx tz (b % 8) (b / 8) (k.fit a b)
  /-- a value without polynomials has the largest range -/
  block : ∀ a < 5, ∀ b < 64, blockRange all ((k.fit a b).2.within (k.ru b) (k.rv b)) (k.ru b) (k.rv b) (r.block a b) ∨ r.block a b = ⟨-FAR, FAR⟩
  rough : ∀ a < 5, ∀ c : Cell, c.InTile → w.Found k tx tz a c (r.rough a c)
  coarse : ∀ a < 5, ∀ c : Cell, c.InTile → w.Found k tx tz a c (r.coarse a c)
  all : ∀ a < 5, ∀ c : Cell, c.InTile → ∃ l : List Nat, l.Perm (octaves 0 (2 * w.k.n a)) ∧ w.cellSum a l tx tz k.tu k.tv c (r.value a c) ∧ bothSides all (r.value a c) (w.k.near a) (r.all a c)
  steps : ∀ s ∈ r.steps, ∀ c : Cell, c.InTile → w.Found k tx tz C c (s c)
  stage : ∀ m < 4, ∀ a < 5, ∀ c : Cell, c.InTile → w.Found k tx tz a c (r.stage m a c)
  blockDepth : ∀ b < 64, FromDepth d0 (fun a => r.block a b) (r.blockDepth b)
  stageDepth : ∀ m < 4, ∀ c : Cell, c.InTile → FromDepth d0 (fun a => r.stage m a c) (r.stageDepth m c)

/-! ## Every range has the value in it -/

theorem consts_depth : ∀ lb < 2, ∀ a < 5, C ≤ a → (1 / 10 ≤ (gameEst (consts lb) a).e ∧ (gameEst (consts lb) a).e ≤ 1 ∧ 100 * u * ((gameEst (consts lb) a).m + 1) ≤ (gameEst (consts lb) a).e) ∧
    (floatEst (consts lb) a).m + (floatEst (consts lb) a).e ≤ if a = W then 298 / 100 else 100 := by decide +kernel

section
variable {w : World} {tx tz : Int} {k : Work} {a : Nat} {c : Cell} {v : Rat} {s : Span}

theorem World.Made.fitted {d0 : Rat} {r : Views} (h : w.Made k d0 tx tz r) (ha : a < 5) (hc : c.InTile) : w.Fitted a tx tz k.tu k.tv c (k.fit a c.block) (k.ru c.block) (k.rv c.block) := by
  have hb : c.block < 64 := by unfold Cell.block; unfold Cell.InTile at hc; omega
  have e : c.block % 8 = c.1 / 8 ∧ c.block / 8 = c.2 / 8 := by unfold Cell.block; unfold Cell.InTile at hc; omega
  have := h.fit a ha _ hb
  rw [e.1, e.2] at this
  exact ⟨this, rfl, rfl⟩

theorem World.Found.holds (hr : w.Ready tx tz k.tu k.tv) (hf : AxisFits w.k a) (ha : a < 5) (hc : c.InTile) (hp : w.Fitted a tx tz k.tu k.tv c (k.fit a c.block) (k.ru c.block) (k.rv c.block))
    (h : w.Found k tx tz a c s) (hv : (gameEst w.k a).Of v (w.cellExact a tx tz c)) : s.Holds v := by
  cases h with
  | rough h => exact rough_has hr hf ha hc hv hp h
  | coarse hl hx h => exact coarse_has hr hf ha hc hv hp hl hx h
  | full hl hx h => exact (all_has hr hf hc hv hl hx h).1
  | step h2 h1 hl hx h => exact step_has hr hf ha hc hv hp h1 h2 hl hx h
  | finer h2 h1 hl hx h => exact finer_has hr hf ha hc hv hp h1 h2 hl hx h

/-- what `find_depth` needs -/
theorem covers_of {V : Rat} {e : Est} (hV : ab V ≤ e.m) (he : 0 ≤ e.e) (h : ∀ v, e.Of v V → s.Holds v) : Covers s V e.e := by
  have a := h (V - e.e) ⟨hV, by rw [show V - e.e - V = -e.e by grind, ab_neg, ab_of_nonneg he]; exact Rat.le_refl⟩
  have b := h (V + e.e) ⟨hV, by rw [show V + e.e - V = e.e by grind, ab_of_nonneg he]; exact Rat.le_refl⟩
  exact ⟨a.has.1, b.has.2, a.most⟩
end

theorem wide_has {v : Rat} (h : ab v ≤ 1000000) : (⟨-FAR, FAR⟩ : Span).Holds v := by
  have := ab_le.1 h
  have f : FAR = 100000000 := rfl
  refine ⟨⟨by dsimp only; grind, by dsimp only; grind⟩, by decide +kernel, by decide +kernel⟩

/-- the depth is never large -/
theorem depth_small {w : Rat} {c e d : Rat} {y : Int} (hf : ab w ≤ 298 / 100) (hd : gameDepth all c e w y d) : -1000000 ≤ trunc d ∧ trunc d ≤ 1000000 := by
  have H := height_rat y
  obtain ⟨t, ht, hd⟩ := hd
  obtain ⟨g, g1, g2, g3, g4⟩ := gameLand_off (Rat.le_trans hf (by decide +kernel)) ht
  have most : -2801 / 1000 ≤ landX c e g ∧ landX c e g ≤ 1501 / 1000 := smooth_range (by decide +kernel) fun p hp => by
    have := numbers_ok.1 p hp; exact erosion_most this.1 this.2 g2 (Rat.le_of_lt g3)
  have G := ab_le.1 (gameSum_off g4 (by rw [ab_le]; constructor <;> grind) hd)
  unfold depthX at G
  have k3 : 10000 * (390 * u) ≤ 1 := by decide +kernel
  have a := trunc_mono (show ((-1000000 : Int) : Rat) ≤ d by show (-1000000 : Rat) ≤ d; grind)
  have b := trunc_mono (show d ≤ ((1000000 : Int) : Rat) by show d ≤ (1000000 : Rat); grind)
  rw [trunc_int] at a b
  exact ⟨a, b⟩

/-- **A tile is right** -/
theorem tile_ok {w : World} {lb : Nat} (hb : lb < 2) (hk : w.k = consts lb) (hw : w.Ok) {y : Int} {d0 : Rat} (h0 : depth0 all y d0) {t : Target} (ht : mayCave all d0 t.depth)
    {g : Climate} (hg : w.Shows y g) {tx tz : Int} (hx : Close tx) (hz : Close tz) {k : Work} {r : Views} (h : w.Made k d0 tx tz r) : TileOk single t g tx tz r := by
  have hr := ready hb hk hw hx hz h.placed
  have fits := fun a (ha : a < 5) => fits (w := w) hb hk ha
  -- cubiomes
  have game : ∀ c : Cell, c.InTile → ∃ (f : Nat → Rat) (d : Rat), (∀ a < 5, all.mul (f a) 10000 (g.tileValue tx tz a c) ∧ IsSingle (g.tileValue tx tz a c) ∧
      (gameEst w.k a).Of (g.tileValue tx tz a c) (w.cellExact a tx tz c) ∧ ab (f a) ≤ (floatEst w.k a).m + (floatEst w.k a).e) ∧
      gameDepth all (f C) (f E) (f W) y d ∧ g.tileDepth tx tz c = trunc d := by
    intro c hc
    obtain ⟨p, f, d, hp, hf, hd, e⟩ := hg (cx tx c.1) (cx tz c.2) (hx.cell hc.1) (hz.cell hc.2)
    refine ⟨f, d, fun a ha => ?_, hd, e⟩
    obtain ⟨f1, f2, f3⟩ := hf a ha
    have := cell_game hr ha hc hp f1 f2
    exact ⟨f2, f3, this.1, this.2⟩
  have small : ∀ c : Cell, c.InTile → ∀ a < 5, ab (g.tileValue tx tz a c) ≤ 1000000 := fun c hc a ha => by
    obtain ⟨f, d, hf, _⟩ := game c hc
    exact small_game hr ha (hf a ha).2.2.1
  have facts := fun a ha h => consts_depth lb hb a ha h
  rw [← hk] at facts
  have found : ∀ a < 5, ∀ c : Cell, c.InTile → ∀ s, w.Found k tx tz a c s → ∀ v, (gameEst w.k a).Of v (w.cellExact a tx tz c) → s.Holds v :=
    fun a ha c hc s hs v hv => hs.holds hr (fits a ha) ha hc (h.fitted ha hc) hv
  have value : ∀ a < 5, ∀ c : Cell, c.InTile → ∀ s, w.Found k tx tz a c s → s.has (g.tileValue tx tz a c) := fun a ha c hc s hs => by
    obtain ⟨f, d, hf, _⟩ := game c hc
    exact (found a ha c hc s hs _ (hf a ha).2.2.1).has
  have blocks : ∀ a < 5, ∀ c : Cell, c.InTile → ∀ v, (gameEst w.k a).Of v (w.cellExact a tx tz c) → (r.block a c.block).Holds v := fun a ha c hc v hv => by
    have hb : c.block < 64 := by unfold Cell.block; unfold Cell.InTile at hc; omega
    rcases h.block a ha _ hb with e | e
    · exact block_has hr (fits a ha) ha hc hv (h.fitted ha hc) e
    · rw [e]; exact wide_has (small_game hr ha hv)
  -- the depth, from any ranges that are right
  have depth : ∀ c : Cell, c.InTile → ∀ (x : Nat → Span) (s : Span), (∀ a < 5, ∀ v, (gameEst w.k a).Of v (w.cellExact a tx tz c) → (x a).Holds v) → FromDepth d0 x s → s.hasInt (g.tileDepth tx tz c) := by
    intro c hc x s hx ⟨n, i, q, l, hi, hl, e, es⟩
    obtain ⟨f, d, hf, hd, ed⟩ := game c hc
    rw [ed, es]
    have lane : LaneOk (q i) (fun a => w.cellExact a tx tz c) (fun a => (gameEst w.k a).e) := by
      refine ⟨fun a h1 h2 => ?_, fun a h1 h2 => ?_⟩
      · rw [e a h1 h2]
        have := (hf a h2).2.2.1
        exact covers_of this.most this.e0 (hx a h2)
      · obtain ⟨⟨k1, k2, k3⟩, _⟩ := facts a h2 h1
        refine ⟨k1, k2, Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (Rat.add_le_add_right.2 (hf a h2).2.2.1.most) (by decide +kernel)) k3⟩
    have small : ∀ a, C ≤ a → a < 5 → ab (f a) ≤ if a = W then 298 / 100 else 100 := fun a h1 h2 => Rat.le_trans (hf a h2).2.2.2 (facts a h2 h1).2
    exact has_hasInt (findDepth_has h0 hl hi lane (fun a h1 h2 => ⟨(hf a h2).1, (hf a h2).2.2.1.off⟩) ⟨small C (by decide) (by decide), small E (by decide) (by decide), small W (by decide) (by decide)⟩ hd)
  have sW : ∀ (f : Nat → Rat), (∀ a < 5, ab (f a) ≤ (floatEst w.k a).m + (floatEst w.k a).e) → ab (f W) ≤ 298 / 100 := fun f hf => Rat.le_trans (hf W (by decide)) (facts W (by decide) (by decide)).2
  refine ⟨fun c hc => ?_, fun hn c hc => ?_, ?_⟩
  · obtain ⟨f, d, hf, hd, ed⟩ := game c hc
    exact ⟨fun a ha => (hf a ha).2.1, fun a ha => ab_le.1 (small c hc a ha), by rw [ed]; exact depth_small (sW f fun a ha => (hf a ha).2.2.2) hd⟩
  · obtain ⟨f, d, hf, hd, ed⟩ := game c hc
    have ed : g.depth (cx tx c.1) (cx tz c.2) = trunc d := ed
    unfold Climate.np
    rw [ed]
    exact no_caves_here h0 (hn ▸ ht) (hf W (by decide)).1 (sW f fun a ha => (hf a ha).2.2.2) hd
  · exact {
      block := fun a ha c hc => by obtain ⟨f, d, hf, _⟩ := game c hc; exact (blocks a ha c hc _ (hf a ha).2.2.1).has
      rough := fun a ha c hc => value a ha c hc _ (h.rough a ha c hc)
      coarse := fun a ha c hc => value a ha c hc _ (h.coarse a ha c hc)
      all := fun a ha c hc => by
        obtain ⟨f, d, hf, _⟩ := game c hc
        obtain ⟨l, h1, h2, h3⟩ := h.all a ha c hc
        have := all_has hr (fits a ha) hc (hf a ha).2.2.1 h1 h2 h3
        exact ⟨this.1.has, this.2.has⟩
      steps := fun s hs c hc => value C (by decide) c hc _ (h.steps s hs c hc)
      stage := fun m hm a ha c hc => value a ha c hc _ (h.stage m hm a ha c hc)
      blockDepth := fun c hc => depth c hc _ _ (fun a ha v hv => blocks a ha c hc v hv) (h.blockDepth _ (by unfold Cell.block; unfold Cell.InTile at hc; omega))
      stageDepth := fun m hm c hc => depth c hc _ _ (fun a ha v hv => found a ha c hc _ (h.stage m hm a ha c hc) v hv) (h.stageDepth m hm c hc) }

/-! ## The measurement -/

/-- how far out a patch can go, in cells: 67 million blocks, more than twice as far as the world border -/
def Inside (x z : Int) : Prop := -16777000 ≤ x ∧ x ≤ 16777000 ∧ -16777000 ≤ z ∧ z ≤ 16777000

theorem close_of {x : Int} (h0 : -16777001 ≤ x) (h1 : x ≤ 16777001) : Close (x / 64) := by
  have a : -16777065 ≤ 64 * (x / 64) ∧ 64 * (x / 64) ≤ 16777001 := by omega
  have b : (-16777065 : Rat) ≤ ((64 * (x / 64) : Int) : Rat) := by have := Rat.intCast_le_intCast.2 a.1; exact this
  have c : ((64 * (x / 64) : Int) : Rat) ≤ 16777001 := by have := Rat.intCast_le_intCast.2 a.2; exact this
  have e : ((64 * (x / 64) : Int) : Rat) = 64 * ((x / 64 : Int) : Rat) := by push_cast; rfl
  rw [e] at b c
  have : ab (64 * ((x / 64 : Int) : Rat)) ≤ 16777065 := by rw [ab_le]; constructor <;> grind
  unfold Close tile0 reach; grind

/-- the fill only comes to tiles that are near enough -/
theorem touched_close {pas : Int → Int → Bool} {x0 z0 tx tz : Int} (h0 : pas x0 z0 = true) (inside : ∀ x z, InPatch pas x0 z0 x z → Inside x z) (h : Touched pas x0 z0 tx tz) : Close tx ∧ Close tz := by
  rcases h with ⟨rfl, rfl⟩ | ⟨x, z, x', z', h1, h2, rfl, rfl⟩
  · have := inside x0 z0 (.start h0)
    unfold Inside at this
    exact ⟨close_of (by omega) (by omega), close_of (by omega) (by omega)⟩
  · have := inside x z h1
    unfold Inside at this; unfold Beside at h2
    exact ⟨close_of (by omega) (by omega), close_of (by omega) (by omega)⟩

/-- **What MC-Measure counts is right.**

- `w` is the world: the noises that `setBiomeSeed` makes from the seed, whatever they are (`World.Ok` only says that a noise has a permutation of the numbers from 0 to 255 and
  offsets from 0 to 256), with the numbers from fast.c for a normal world or for large biomes (`consts lb`)
- `g` is the climate that cubiomes calculates for this world at height `y`, with rounding
- `t` is what `target_init` and `plan_init` make for the biome at the start and for the height
- `views tx tz` are the ranges in the tile `tx tz`, calculated as in tile.c from what is in `work tx tz`, with rounding
- `p` is how the measurement ends, for any number of workers that do their steps in any order. It wasn't cut off at `MAX_CELLS`

Rounding can be anything that `all` in Round.lean has. And the patch must not go further than `Inside`.

Then the count is the number of cells that have the biome in cubiomes and can be reached from the start by going from cell to cell to one of the 4 next to it, through cells with
the biome or with a river that it bridges (`exactState` is not 0). `l` is a list of these cells, all of them and each of them once. -/
theorem measure_right {w : World} {lb : Nat} (hb : lb < 2) (hk : w.k = consts lb) (hw : w.Ok) {y : Int} {g : Climate} (hg : w.Shows y g)
    {n : Nat} {t : Target} (hs : Setting single n t) {d0 : Rat} (h0 : depth0 all y d0) (ht : mayCave all d0 t.depth)
    {work : Int → Int → Work} {views : Int → Int → Views} (hv : ∀ tx tz, Close tx → Close tz → w.Made (work tx tz) d0 tx tz (views tx tz))
    {x0 z0 : Int} (start : climateToBiome (g.np x0 z0) = t.biome)
    (inside : ∀ x z, InPatch (fun x z => exactState t.biome (g.np x z) != 0) x0 z0 x z → Inside x z)
    {p : Patch} (run : Runs (fun tx tz => tileAsker single n t (views tx tz) (g.tileValue tx tz) (g.tileDepth tx tz)) x0 z0 p) (done : p.done) (whole : p.capped = false) :
    ∃ l : List (Int × Int), l.Nodup ∧
      (∀ x z, (x, z) ∈ l ↔ InPatch (fun x z => exactState t.biome (g.np x z) != 0) x0 z0 x z ∧ climateToBiome (g.np x z) = t.biome) ∧
      p.count = l.length := by
  have first : (exactState t.biome (g.np x0 z0) != 0) = true := by unfold exactState stateOf; rw [ite_eq_left start]; rfl
  obtain ⟨l, h1, h2, h3⟩ := measure_correct hs (fun tx tz hc => by
    obtain ⟨hx, hz⟩ := touched_close first inside hc
    exact tile_ok hb hk hw h0 ht hg hx hz (hv tx tz hx hz)) start run done whole
  refine ⟨l, h1, fun x z => (h2 x z).trans (and_congr_right fun _ => ?_), h3⟩
  unfold exactState stateOf
  constructor
  · intro h
    split at h
    · assumption
    · split at h <;> (try split at h) <;> cases h
  · intro h; rw [ite_eq_left h]

end MeasureProof
