import MeasureProof.Depths
import MeasureProof.Patch
import MeasureProof.Single

/-! # Tiles, and the whole measurement

`tile_start` and `tile_blocks` for one tile (`set_up`, `patch_blocks` and `write_blocks` in tile.c), and what comes out in
the end: `measure_correct`. -/

namespace MeasureProof

/-- the climate of a world from cubiomes: `value a x z` is a climate value of cell `(x, z)` times 10000, a float that is not
rounded towards 0 yet (`exact_value`), and `depth x z` is `np[4]` at the height that is measured -/
structure Climate where
  value : Nat → Int → Int → Rat
  depth : Int → Int → Int

/-- `np` of a cell -/
def Climate.np (w : Climate) (x z : Int) : NP := npOf (fun a => w.value a x z) (w.depth x z)

/-- the climate in tile `(tx, tz)` -/
def Climate.tileValue (w : Climate) (tx tz : Int) (a : Nat) (c : Cell) : Rat := w.value a (cx tx c.1) (cx tz c.2)
def Climate.tileDepth (w : Climate) (tx tz : Int) (c : Cell) : Int := w.depth (cx tx c.1) (cx tz c.2)

/-- a row from its bits -/
def rowOf (f : Nat → Bool) : Row := (List.range 64).foldl (fun r i => r ||| (if f i then (1 : Row) <<< i else 0)) 0

/-- `QUARTER(q)` -/
def quarter (q : Nat) : Row := (0x0f0f0f0f : Row) <<< (q % 2 * 4 + q / 2 * 4 * 8)

/-- the quarters that `begin` starts, `new` -/
def newBlocks (want begun : Row) : Row :=
  (List.range 4).foldl (fun r q => if want &&& ~~~begun &&& quarter q ≠ 0 then r ||| quarter q else r) 0

/-- `t->open | t->deep`, for all blocks at once -/
def slowBlocks (F : Floats) (t : Target) (r : Views) : Row := rowOf fun b => (beginBlock F t r b).opn || (beginBlock F t r b).deep

/-- the cells of the vector that cell `(i, j)` is in, with `n` lanes -/
def vector (n i j : Nat) : Nat → Cell := fun k => (i / n * n + k, j)

/-- what a cell is in `write_blocks`: its state, and where that is `NONE` the answer of `exact_state` -/
def tileCell (F : Floats) (n : Nat) (t : Target) (r : Views) (v : Nat → Cell → Rat) (dep : Cell → Int) (i j : Nat) : Nat :=
  let s := cellAt F n t r v (blockOf i j) (vector n i j) (i % n)
  if s = NONE then askExact t (npOf (fun a => v a (i, j)) (dep (i, j))) else s

/-- `write_blocks` for `count` or for `pass`: the cells of the blocks in `out` are written, the others stay -/
def write (out : Row) (old : Rows) (f : Nat → Nat → Bool) : Rows :=
  Rows.make fun j => (old.row j &&& ~~~(sureRow out j)) ||| rowOf fun i => out.getLsbD (blockOf i j) && f i j

/-- what a tile remembers: the blocks that are started (`t->begun`). `asked` isn't in C. It has the blocks that were asked for,
so that `Asker.Ok.given` says that no block is asked for twice: `cell_states` and `cell_depths` don't work twice -/
structure Asked where
  begun : Row
  asked : Row

/-- `tile_start` and `tile_blocks` -/
def tileAsker (F : Floats) (n : Nat) (t : Target) (r : Views) (v : Nat → Cell → Rat) (dep : Cell → Int) : Asker where
  σ := Asked
  start := ⟨0, 0⟩
  ask s want count pass :=
    let new := newBlocks want s.begun
    let begun := s.begun ||| new
    let slow := slowBlocks F t r &&& begun
    let out := new &&& ~~~slow ||| want &&& slow
    (out, write out count fun i j => tileCell F n t r v dep i j == 2,
      write out pass fun i j => tileCell F n t r v dep i j == 1 || tileCell F n t r v dep i j == 2, ⟨begun, s.asked ||| want⟩)

/-! ## The bits -/

theorem rowOf_spec (f : Nat → Bool) (n : Nat) : (rowOf f).getLsbD n = (decide (n < 64) && f n) := by
  have key : ∀ m ≤ 64, ∀ n, ((List.range m).foldl (fun r i => r ||| (if f i then (1 : Row) <<< i else 0)) (0 : Row)).getLsbD n = (decide (n < m) && f n) := by
    intro m
    induction m with
    | zero => intro _ n; simp
    | succ m ih =>
      intro hm n
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, BitVec.getLsbD_or, ih (by omega)]
      have : (if f m then (1 : Row) <<< m else 0).getLsbD n = (decide (n = m) && f m) := by
        split
        · rename_i h; rw [h, BitVec.getLsbD_shiftLeft, one_bit]
          by_cases h1 : n < m
          · simp [h1, show n ≠ m by omega]
          · by_cases h2 : n = m
            · subst h2; simp; omega
            · simp [show ¬ (n - m = 0) by omega, h2]
        · rename_i h; simp [Bool.eq_false_iff.2 h]
      rw [this]
      by_cases h1 : n = m
      · subst h1; simp
      · by_cases h2 : n < m
        · simp [h1, h2, show n < m + 1 by omega]
        · simp [h1, h2, show ¬ n < m + 1 by omega]
  exact key 64 (Nat.le_refl _) n

theorem write_spec {out : Row} {old : Rows} {f : Nat → Nat → Bool} {i j : Nat} (hi : i < 64) (hj : j < 64) :
    (write out old f).bit i j = if out.getLsbD (blockOf i j) then f i j else old.bit i j := by
  unfold write
  rw [bit_make hj, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, sureRow_spec hj, rowOf_spec]
  unfold Rows.bit
  cases out.getLsbD (blockOf i j) <;> simp [hi]

theorem quarter_all : ∀ k < 64, ∃ q < 4, (quarter q).getLsbD k = true := by decide +kernel

theorem newBlocks_spec {want begun : Row} {k : Nat} (h1 : want.getLsbD k = true) (h2 : begun.getLsbD k = false) : (newBlocks want begun).getLsbD k = true := by
  have hk : k < 64 := BitVec.lt_of_getLsbD h1
  obtain ⟨q, hq, h3⟩ := quarter_all k hk
  have hne : want &&& ~~~begun &&& quarter q ≠ 0 := by
    intro h
    have := congrArg (fun r : Row => r.getLsbD k) h
    rw [BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_not, h1, h2, h3] at this
    simp [hk] at this
  have keep : ∀ (l : List Nat) (r : Row), (r.getLsbD k = true ∨ q ∈ l) →
      (l.foldl (fun r q => if want &&& ~~~begun &&& quarter q ≠ 0 then r ||| quarter q else r) r).getLsbD k = true := by
    intro l
    induction l with
    | nil => intro r h; simpa using h
    | cons a l ih =>
      intro r h
      rw [List.foldl_cons]
      apply ih
      rcases h with h | h
      · left; split
        · rw [BitVec.getLsbD_or, h]; rfl
        · exact h
      · rcases List.mem_cons.1 h with rfl | h
        · left; rw [ite_eq_left hne, BitVec.getLsbD_or, h3, Bool.or_true]
        · exact Or.inr h
  exact keep _ _ (Or.inr (List.mem_range.2 hq))

/-! ## Tiles are right -/

/-- all that a tile needs, except the ranges -/
structure Setting (F : Floats) (n : Nat) (t : Target) (w : Climate) : Prop where
  /-- vectors have 4 or 8 lanes -/
  lanes : n = 4 ∨ n = 8
  /-- the target is what `plan_init` makes for the biome: the number of its cave, or a plan with the climate values in some order -/
  leaf : t.Leaf
  plan : t.leaf = none → ∃ ax, Order t.biome ax ∧ t.plan = planInit F t.biome ax
  /-- the climate values are floats and at most 10^6, like the depth -/
  values : ∀ x z, Values F (fun a => w.value a x z) (w.depth x z)
  /-- `target_init` only says that there are no caves where that is right -/
  air : t.depth = false → ∀ x z, NoCaves (w.np x z)

variable {F : Floats} {n : Nat} {t : Target} {w : Climate}

theorem tileCell_spec (h : Setting F n t w) {tx tz : Int} {r : Views} (hr : r.Sound (w.tileValue tx tz) (w.tileDepth tx tz)) {i j : Nat} (hi : i < 64) (hj : j < 64) :
    tileCell F n t r (w.tileValue tx tz) (w.tileDepth tx tz) i j = exactState t.biome (w.np (cx tx i) (cx tz j)) := by
  have hc : vector n i j (i % n) = (i, j) := by
    unfold vector; rw [Nat.div_add_mod']
  have hb : (vector n i j (i % n)).block = blockOf i j := by rw [hc]; rfl
  have hn : i % n < n := Nat.mod_lt _ (by rcases h.lanes with h | h <;> omega)
  have hv : Values F (fun a => w.tileValue tx tz a (vector n i j (i % n))) (w.tileDepth tx tz (vector n i j (i % n))) := by
    rw [hc]; exact h.values _ _
  have ha : t.depth = false → NoCaves (npOf (fun a => w.tileValue tx tz a (vector n i j (i % n))) (w.tileDepth tx tz (vector n i j (i % n)))) := by
    rw [hc]; exact fun hd => h.air hd _ _
  have := cellAt_spec (F := F) (t := t) (r := r) (v := w.tileValue tx tz) (dep := w.tileDepth tx tz) (n := n) (b := blockOf i j)
    (c := vector n i j) (k := i % n) (fun hl => by obtain ⟨ax, h1, h2⟩ := h.plan hl; rw [h2]; exact plan_ok F t.biome h1) h.leaf hr hn
    (by rw [hc]; exact ⟨hi, hj⟩) hb hv ha
  unfold tileCell
  dsimp only
  rw [hc] at this
  split
  · rename_i h1
    exact askExact_eq (h.values _ _).fits fun hd => h.air hd _ _
  · rename_i h1
    exact this.resolve_right h1

/-- **`tile_start` and `tile_blocks` do what the flood fill needs**, with the exact states of the cells -/
theorem tileAsker_ok (h : Setting F n t w) {tx tz : Int} {r : Views} (hr : r.Sound (w.tileValue tx tz) (w.tileDepth tx tz)) :
    Nonempty ((tileAsker F n t r (w.tileValue tx tz) (w.tileDepth tx tz)).Ok
      (tileOf (fun x z => exactState t.biome (w.np x z) == 2) tx tz) (tileOf (fun x z => exactState t.biome (w.np x z) != 0) tx tz)) := by
  have out_spec : ∀ (s : Asked) (want : Row), (∀ k, want.getLsbD k = true → ((s.begun &&& ~~~(slowBlocks F t r)) ||| s.asked).getLsbD k = false) →
      ∀ k, want.getLsbD k = true → (newBlocks want s.begun &&& ~~~(slowBlocks F t r &&& (s.begun ||| newBlocks want s.begun)) |||
        want &&& (slowBlocks F t r &&& (s.begun ||| newBlocks want s.begun))).getLsbD k = true := by
    intro s want hw k hk
    have hlt : k < 64 := BitVec.lt_of_getLsbD hk
    have h0 := hw k hk
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hlt, decide_true, Bool.true_and, hk] at h0 ⊢
    cases h1 : s.begun.getLsbD k
    · rw [newBlocks_spec hk h1]; cases (slowBlocks F t r).getLsbD k <;> rfl
    · rw [h1] at h0
      cases h2 : (slowBlocks F t r).getLsbD k
      · rw [h2] at h0; cases h0
      · simp
  refine ⟨{
    given := fun s => (s.begun &&& ~~~(slowBlocks F t r)) ||| s.asked
    start := fun k => by simp [tileAsker]
    all := fun s want count pass hw k hk => out_spec s want hw k hk
    only := fun s want count pass hw k hk => ?_
    right := fun s want count pass hw i j hi hj ho => ?_
    same := fun s want count pass hw i j hi hj ho => ?_ }⟩
  · by_cases hwant : want.getLsbD k = true
    · exact Or.inr (out_spec s want hw k hwant)
    · have hlt : k < 64 := BitVec.lt_of_getLsbD hk
      have hwant := Bool.eq_false_iff.2 hwant
      dsimp only [tileAsker] at hk ⊢
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hlt, decide_true, Bool.true_and, hwant, Bool.or_false, Bool.false_and] at hk ⊢
      revert hk
      cases s.begun.getLsbD k <;> cases s.asked.getLsbD k <;> cases (slowBlocks F t r).getLsbD k <;> cases (newBlocks want s.begun).getLsbD k <;> simp
  · dsimp only [tileAsker] at ho ⊢
    rw [write_spec hi hj, write_spec hi hj, ho, ite_eq_left rfl, ite_eq_left rfl, tileCell_spec h hr hi hj]
    unfold tileOf
    dsimp only
    refine ⟨rfl, ?_⟩
    rcases stateOf_le climateToBiome t.biome (w.np (cx tx i) (cx tz j)) with h1 | h1 | h1 <;> unfold exactState <;> rw [h1] <;> rfl
  · dsimp only [tileAsker] at ho ⊢
    rw [write_spec hi hj, write_spec hi hj, ho]
    exact ⟨rfl, rfl⟩

/-- **The measurement is right**, if the ranges are. All calculations are in single precision (`single`). `w` is the climate of
the world in cubiomes, and `t` is the biome at the start with its plan. For every tile there are ranges `views tx tz` that have the climate of each cell in them (`Views.Sound`).

Then, whatever order the workers do their steps in: when a measurement is done and wasn't cut off at `MAX_CELLS`, its count is
the number of cells that have the biome (2 in `exactState`) and can be reached from the start by going from cell to cell to one
of the 4 next to it, through cells with the biome or with a river that it bridges (not 0). `l` is a list of these cells, all of
them and each of them once. -/
theorem measure_correct (h : Setting single n t w) {views : Int → Int → Views}
    (hr : ∀ tx tz, (views tx tz).Sound (w.tileValue tx tz) (w.tileDepth tx tz)) {x0 z0 : Int} (hs : climateToBiome (w.np x0 z0) = t.biome)
    {p : Patch} (run : Runs (fun tx tz => tileAsker single n t (views tx tz) (w.tileValue tx tz) (w.tileDepth tx tz)) x0 z0 p)
    (hd : p.done) (hc : p.capped = false) :
    ∃ l : List (Int × Int), l.Nodup ∧
      (∀ x z, (x, z) ∈ l ↔ InPatch (fun x z => exactState t.biome (w.np x z) != 0) x0 z0 x z ∧ exactState t.biome (w.np x z) = 2) ∧
      p.count = l.length := by
  have h2 : exactState t.biome (w.np x0 z0) = 2 := by unfold exactState stateOf; rw [ite_eq_left hs]
  obtain ⟨l, h3, h4, h5⟩ := count_correct (cnt := fun x z => exactState t.biome (w.np x z) == 2) (pas := fun x z => exactState t.biome (w.np x z) != 0)
    (by rw [h2]; rfl) (fun tx tz => tileAsker_ok h (hr tx tz)) run hd hc
  exact ⟨l, h3, fun x z => by rw [h4 x z, beq_iff_eq], h5⟩

/-! ## The assumptions can be met

Nothing would be proven if they contradicted each other. -/

/-- every climate has ranges that are right: as wide as possible, and then cubiomes is asked for everything -/
theorem views_exist (h : Setting F n t w) (tx tz : Int) : ∃ r : Views, r.Sound (w.tileValue tx tz) (w.tileDepth tx tz) := by
  have wide : ∀ a < 5, ∀ c : Cell, (⟨-FAR, FAR⟩ : Span).has (w.tileValue tx tz a c) := by
    intro a ha c
    have := (h.values (cx tx c.1) (cx tz c.2)).small a ha
    unfold Span.has FAR Climate.tileValue; dsimp only; grind
  have deep : ∀ c : Cell, (⟨-FAR, FAR⟩ : Span).hasInt (w.tileDepth tx tz c) := by
    intro c
    have := (h.values (cx tx c.1) (cx tz c.2)).depth
    have e1 : trunc FAR = 100000000 := trunc_int 100000000
    have e2 : trunc (-FAR) = -100000000 := trunc_int (-100000000)
    unfold Span.hasInt Climate.tileDepth; dsimp only; omega
  exact ⟨{ block := fun _ _ => ⟨-FAR, FAR⟩, rough := fun _ _ => ⟨-FAR, FAR⟩, coarse := fun _ _ => ⟨-FAR, FAR⟩, fine := fun _ => false
           value := w.tileValue tx tz, all := fun _ _ => ⟨-FAR, FAR⟩, steps := [], stage := fun _ _ _ => ⟨-FAR, FAR⟩
           blockDepth := fun _ _ => ⟨-FAR, FAR⟩, stageDepth := fun _ _ _ => ⟨-FAR, FAR⟩ },
    { block := fun a ha c _ => wide a ha c, rough := fun a ha c _ => wide a ha c, coarse := fun a ha c _ => wide a ha c
      all := fun a ha c _ => ⟨wide a ha c, wide a ha c⟩, steps := (fun _ h => nomatch h), stage := fun _ _ a ha c _ => wide a ha c
      blockDepth := fun _ c _ _ => deep c, stageDepth := fun _ _ _ c _ _ => deep c }⟩

end MeasureProof
