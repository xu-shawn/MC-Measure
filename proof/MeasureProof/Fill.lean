import MeasureProof.Bits

/-! # The flood fill inside of one tile

`fillTile` is the part of `fill_tile` in measure.c between the two locks: it continues the fill through a tile from the
cells in `from`, and asks for the blocks of 8 x 8 cells that it touches. Cell `(i, j)` is bit `i` of row `j`.

The loops are written with `partial_fixpoint`: `none` is a loop that never ends, and everything that is proven here is
about the result when there is one. -/

namespace MeasureProof

/-- `uint64_t x[TILE]` -/
structure Rows where
  rows : Vector Row 64

namespace Rows
/-- `x[j]` -/
def row (x : Rows) (j : Nat) : Row := x.rows[j]?.getD 0
/-- is cell `(i, j)` in there -/
def bit (x : Rows) (i j : Nat) : Bool := (x.row j).getLsbD i
/-- the array with `x[j] = g j` -/
def make (g : Nat → Row) : Rows := ⟨Vector.ofFn fun j => g j.val⟩
/-- `x[j] = r` -/
def set (x : Rows) (j : Nat) (r : Row) : Rows := ⟨x.rows.setIfInBounds j r⟩
/-- all rows 0 -/
def zero : Rows := make fun _ => 0
instance : Inhabited Rows := ⟨zero⟩

theorem row_make (g : Nat → Row) (j : Nat) : (make g).row j = if j < 64 then g j else 0 := by
  unfold row make
  by_cases h : j < 64 <;> simp [h]

theorem row_set (x : Rows) (j k : Nat) (r : Row) : (x.set j r).row k = if j = k ∧ k < 64 then r else x.row k := by
  unfold row set
  by_cases h : j = k
  · subst h
    by_cases hj : j < 64 <;> simp [hj]
  · simp [h]

theorem bit_lt {x : Rows} {i j : Nat} (h : x.bit i j = true) : i < 64 ∧ j < 64 := by
  constructor
  · exact BitVec.lt_of_getLsbD h
  · apply Classical.byContradiction
    intro hj
    have : x.row j = 0 := by unfold row; simp [show 64 ≤ j by omega]
    simp [bit, this] at h
end Rows

/-- the cells of the blocks in `known`, `sure` in C -/
def sureRow (known : Row) (j : Nat) : Row := blockRow ((known >>> (j / 8 * 8)) &&& 0xff)

/-- the body of the two inner loops: the fill goes on from row `src` into the row `dst` next to it.
`more` is whether anything changed -/
def visit (opn : Rows) (x : Rows × Bool) (src dst : Nat) : Rows × Bool :=
  let (f, more) := x
  if f.row src &&& opn.row dst &&& ~~~(f.row dst) = 0 then (f, more)
  else (f.set dst (f.row dst ||| span (f.row src) (opn.row dst)), true)

/-- `for (int j = 1; j < TILE; j++)`: from each row to the next one -/
def downward (f opn : Rows) (more : Bool) : Rows × Bool :=
  (List.range 63).foldl (fun x n => visit opn x n (n + 1)) (f, more)

/-- `for (int j = TILE - 2; j >= 0; j--)`: from each row to the one before it -/
def upward (f opn : Rows) (more : Bool) : Rows × Bool :=
  (List.range 63).foldl (fun x n => visit opn x (63 - n) (62 - n)) (f, more)

/-- `for (int more = 1; more;) { ... }` -/
def spread (f opn : Rows) : Option Rows :=
  let r := downward f opn false
  let r := upward r.1 opn r.2
  if r.2 then spread r.1 opn else some r.1
partial_fixpoint

/-- What `tile_start` and `tile_blocks` are to the flood fill. `σ` is what they remember (`Scratch`).
`ask s want count pass` gives the blocks that were written, the new `count` and `pass`, and the new state -/
structure Asker where
  σ : Type
  start : σ
  ask : σ → Row → Rows → Rows → Row × Rows × Rows × σ

/-- what a tile looks like after a fill: `known`, `count`, `pass` and the new cells `f` -/
structure Filled where
  known : Row
  count : Rows
  pass : Rows
  f : Rows

/-- the blocks that are touched in row `j` and not known yet -/
def wanted (known : Row) (frm f : Rows) (j : Nat) : Row :=
  let c := frm.row j ||| f.row j <<< 1 ||| f.row j >>> 1 ||| (if j = 0 then 0 else f.row (j - 1)) ||| (if j < 63 then f.row (j + 1) else 0)
  rowBlocks (c &&& ~~~(sureRow known j)) <<< (j / 8 * 8)

/-- the loop `for (;;)` of `fill_tile`. `sc` is `none` until `tile_start` was called (`started`) -/
def fillLoop (o : Asker) (vis frm : Rows) (known : Row) (count pass f : Rows) (sc : Option o.σ) : Option Filled := do
  let opn := Rows.make fun j => pass.row j &&& ~~~(vis.row j) &&& sureRow known j
  let f := Rows.make fun j => span (f.row j ||| frm.row j) (opn.row j)
  let f ← spread f opn
  if ~~~known = 0 then return ⟨known, count, pass, f⟩
  let want := (List.range 64).foldl (init := 0) fun want j => want ||| wanted known frm f j
  if want = 0 then return ⟨known, count, pass, f⟩
  let r := o.ask (sc.getD o.start) want count pass
  fillLoop o vis frm (known ||| r.1) r.2.1 r.2.2.1 f (some r.2.2.2)
partial_fixpoint

/-! ## The loops over the rows

They find the cells that are connected to the start through `opn`, and all of those. -/

/-- two cells side by side -/
def NextTo (i j i' j' : Nat) : Prop := (i = i' ∧ (j + 1 = j' ∨ j' + 1 = j)) ∨ (j = j' ∧ (i + 1 = i' ∨ i' + 1 = i))

/-- the cells of `o` that can be reached from a cell in `s` by going from cell to cell in `o` -/
inductive Conn (o s : Nat → Nat → Prop) : Nat → Nat → Prop
  | base {i j} : s i j → o i j → Conn o s i j
  | step {i j i' j'} : Conn o s i j → NextTo i j i' j' → o i' j' → Conn o s i' j'

theorem span_closed {s m : Row} {i i' : Nat} (h : (span s m).getLsbD i = true) (hi : i + 1 = i' ∨ i' + 1 = i)
    (hm : m.getLsbD i' = true) : (span s m).getLsbD i' = true := by
  rw [span_spec] at *
  obtain ⟨j, h1, h2⟩ := h
  refine ⟨j, h1, fun k h3 h4 => ?_⟩
  by_cases hk : k = i'
  · rw [hk]; exact hm
  · exact h2 k (by omega) (by omega)

theorem span_sound {s m : Row} {C : Nat → Prop} (h0 : ∀ i, s.getLsbD i = true → m.getLsbD i = true → C i)
    (h1 : ∀ i i', C i → (i + 1 = i' ∨ i' + 1 = i) → m.getLsbD i' = true → C i') {i : Nat}
    (h : (span s m).getLsbD i = true) : C i := by
  rw [span_spec] at h
  obtain ⟨j, hs, hr⟩ := h
  have key : ∀ n k, (k + n = j ∨ j + n = k) → min i j ≤ k → k ≤ max i j → C k := by
    intro n
    induction n with
    | zero =>
      intro k hk h2 h3
      obtain rfl : k = j := by omega
      exact h0 k hs (hr k h2 h3)
    | succ n ih =>
      intro k hk h2 h3
      rcases hk with hk | hk
      · exact h1 (k + 1) k (ih (k + 1) (by omega) (by omega) (by omega)) (by omega) (hr k h2 h3)
      · exact h1 (k - 1) k (ih (k - 1) (by omega) (by omega) (by omega)) (by omega) (hr k h2 h3)
  by_cases hij : i ≤ j
  · exact key (j - i) i (by omega) (by omega) (by omega)
  · exact key (i - j) i (by omega) (by omega) (by omega)

/-- `f` has all of `opn` next to its cells in the same row -/
def RowClosed (opn f : Rows) : Prop :=
  ∀ i i' j, f.bit i j = true → (i + 1 = i' ∨ i' + 1 = i) → opn.bit i' j = true → f.bit i' j = true

theorem and_not_zero {a b c : Row} (h : a &&& b &&& ~~~c = 0) {i : Nat} (ha : a.getLsbD i = true)
    (hb : b.getLsbD i = true) : c.getLsbD i = true := by
  have h1 := congrArg (fun r : Row => r.getLsbD i) h
  have hi : i < 64 := BitVec.lt_of_getLsbD ha
  simpa [ha, hb, hi] using h1

/-- what the loops keep: only cells of `C`, all of `f0`, and closed along the rows -/
structure Keeps (opn f0 : Rows) (C : Nat → Nat → Prop) (f : Rows) : Prop where
  sound : ∀ i j, f.bit i j = true → C i j
  mono : ∀ i j, f0.bit i j = true → f.bit i j = true
  closed : RowClosed opn f

theorem visit_keeps {opn f0 : Rows} {C : Nat → Nat → Prop} {x : Rows × Bool} {src dst : Nat}
    (hC : ∀ i j i' j', C i j → NextTo i j i' j' → opn.bit i' j' = true → C i' j')
    (hd : src + 1 = dst ∨ dst + 1 = src) (h : Keeps opn f0 C x.1) : Keeps opn f0 C (visit opn x src dst).1 := by
  obtain ⟨f, more⟩ := x
  dsimp only [visit]
  split
  · exact h
  · have hbit : ∀ i j, (f.set dst (f.row dst ||| span (f.row src) (opn.row dst))).bit i j = true ↔
        f.bit i j = true ∨ (dst = j ∧ j < 64 ∧ (span (f.row src) (opn.row dst)).getLsbD i = true) := by
      intro i j
      unfold Rows.bit
      rw [Rows.row_set]
      by_cases hj : dst = j ∧ j < 64
      · obtain ⟨rfl, hj⟩ := hj
        simp [hj]
      · rw [ite_eq_right hj]
        constructor
        · exact Or.inl
        · rintro (h | ⟨h1, h2, _⟩)
          · exact h
          · exact absurd ⟨h1, h2⟩ hj
    constructor
    · intro i j hb
      rcases (hbit i j).1 hb with hb | ⟨rfl, _, hb⟩
      · exact h.sound i j hb
      · refine span_sound (C := fun i => C i dst) (fun k hs hm => ?_) (fun k k' hk hn hm => ?_) hb
        · exact hC k src k dst (h.sound k src hs) (Or.inl ⟨rfl, hd⟩) hm
        · exact hC k dst k' dst hk (Or.inr ⟨rfl, hn⟩) hm
    · intro i j hb
      exact (hbit i j).2 (Or.inl (h.mono i j hb))
    · intro i i' j hb hn hm
      rcases (hbit i j).1 hb with hb | ⟨rfl, hj, hb⟩
      · exact (hbit i' j).2 (Or.inl (h.closed i i' j hb hn hm))
      · exact (hbit i' dst).2 (Or.inr ⟨rfl, hj, span_closed hb hn hm⟩)

/-- if nothing changed then there was nothing to do -/
theorem visit_same {opn : Rows} {x : Rows × Bool} {src dst : Nat} (h : (visit opn x src dst).2 = false) :
    x.2 = false ∧ (visit opn x src dst).1 = x.1 ∧ x.1.row src &&& opn.row dst &&& ~~~(x.1.row dst) = 0 := by
  obtain ⟨f, more⟩ := x
  dsimp only [visit] at *
  split at h
  · rename_i h0
    rw [ite_eq_left h0]
    exact ⟨h, rfl, h0⟩
  · cases h

theorem sweep_keeps {opn f0 : Rows} {C : Nat → Nat → Prop} (src dst : Nat → Nat)
    (hC : ∀ i j i' j', C i j → NextTo i j i' j' → opn.bit i' j' = true → C i' j') :
    ∀ (l : List Nat), (∀ n ∈ l, src n + 1 = dst n ∨ dst n + 1 = src n) → ∀ x : Rows × Bool, Keeps opn f0 C x.1 →
      Keeps opn f0 C (l.foldl (fun y n => visit opn y (src n) (dst n)) x).1
  | [], _, _, h => h
  | n :: l, hl, _, h =>
    sweep_keeps src dst hC l (fun m hm => hl m (List.mem_cons_of_mem _ hm)) _
      (visit_keeps hC (hl n List.mem_cons_self) h)

theorem sweep_same {opn : Rows} (src dst : Nat → Nat) : ∀ (l : List Nat) (x : Rows × Bool),
    (l.foldl (fun y n => visit opn y (src n) (dst n)) x).2 = false →
      x.2 = false ∧ (l.foldl (fun x n => visit opn x (src n) (dst n)) x).1 = x.1 ∧
        ∀ n ∈ l, x.1.row (src n) &&& opn.row (dst n) &&& ~~~(x.1.row (dst n)) = 0
  | [], x, h => ⟨h, rfl, by simp⟩
  | n :: l, x, h => by
    obtain ⟨h1, h2, h3⟩ := sweep_same src dst l _ h
    obtain ⟨h4, h5, h6⟩ := visit_same h1
    refine ⟨h4, h2.trans h5, fun m hm => ?_⟩
    rcases List.mem_cons.1 hm with rfl | hm
    · exact h6
    · have := h3 m hm
      rwa [h5] at this

theorem downward_same {f opn : Rows} (h : (downward f opn false).2 = false) : (downward f opn false).1 = f ∧
    ∀ j, j < 63 → f.row j &&& opn.row (j + 1) &&& ~~~(f.row (j + 1)) = 0 := by
  unfold downward at *
  obtain ⟨_, h1, h2⟩ := sweep_same (fun n => n) (fun n => n + 1) _ _ h
  exact ⟨h1, fun j hj => h2 j (List.mem_range.2 hj)⟩

theorem upward_same {f opn : Rows} {more : Bool} (h : (upward f opn more).2 = false) : more = false ∧
    (upward f opn more).1 = f ∧ ∀ j, j < 63 → f.row (j + 1) &&& opn.row j &&& ~~~(f.row j) = 0 := by
  unfold upward at *
  obtain ⟨h0, h1, h2⟩ := sweep_same (fun n => 63 - n) (fun n => 62 - n) _ _ h
  refine ⟨h0, h1, fun j hj => ?_⟩
  have := h2 (62 - j) (List.mem_range.2 (by omega))
  simpa only [show 63 - (62 - j) = j + 1 by omega, show 62 - (62 - j) = j by omega] using this

/-- `f` has all of `opn` that is next to one of its cells -/
def Closed (opn f : Rows) : Prop := ∀ i j i' j', f.bit i j = true → NextTo i j i' j' → opn.bit i' j' = true → f.bit i' j' = true

/-- the loops add cells that are connected to those in `f`, until there are no more -/
theorem spread_spec {opn f0 : Rows} {C : Nat → Nat → Prop}
    (hC : ∀ i j i' j', C i j → NextTo i j i' j' → opn.bit i' j' = true → C i' j') (f r : Rows)
    (h : spread f opn = some r) : Keeps opn f0 C f → Keeps opn f0 C r ∧ Closed opn r := by
  refine spread.partial_correctness opn (fun f r => Keeps opn f0 C f → Keeps opn f0 C r ∧ Closed opn r) ?_ f r h
  intro spread ih f r h hf
  have k1 : Keeps opn f0 C (downward f opn false).1 := by
    unfold downward
    exact sweep_keeps (fun n => n) (fun n => n + 1) hC _ (fun _ _ => Or.inl rfl) (f, false) hf
  have k2 : Keeps opn f0 C (upward (downward f opn false).1 opn (downward f opn false).2).1 := by
    unfold upward
    exact sweep_keeps (fun n => 63 - n) (fun n => 62 - n) hC _
      (fun n hn => by have := List.mem_range.1 hn; omega) (_, _) k1
  dsimp only at h
  split at h
  · exact ih _ _ h k2
  · rename_i h0
    obtain rfl := Option.some.inj h
    refine ⟨k2, ?_⟩
    have h0 := Bool.eq_false_iff.2 h0
    obtain ⟨a1, a2, a3⟩ := upward_same h0
    obtain ⟨b2, b3⟩ := downward_same a1
    have e2 : (upward (downward f opn false).1 opn (downward f opn false).2).1 = f := a2.trans b2
    have e1 : (downward f opn false).1 = f := b2
    rw [e2] at k2 ⊢
    intro i j i' j' hb hn hm
    have l1 := Rows.bit_lt hb
    have l2 := Rows.bit_lt hm
    rcases hn with ⟨rfl, rfl | rfl⟩ | ⟨rfl, hn⟩
    · exact and_not_zero (b3 j (by omega)) hb hm
    · have := a3 j' (by omega)
      rw [e1] at this
      exact and_not_zero this hb hm
    · exact k2.closed i i' j hb hn hm

/-! ## The whole tile -/

/-- the number of the block of 8 x 8 cells that a cell is in -/
def blockOf (i j : Nat) : Nat := j / 8 * 8 + i / 8

theorem sureRow_spec {known : Row} {i j : Nat} (_hj : j < 64) :
    (sureRow known j).getLsbD i = (decide (i < 64) && known.getLsbD (blockOf i j)) := by
  unfold sureRow blockOf
  rw [blockRow_spec, BitVec.getLsbD_ushiftRight]

theorem wanted_spec {known : Row} {frm f : Rows} {j k : Nat} (hj : j < 64) :
    (wanted known frm f j).getLsbD k = true ↔ ∃ i, i < 64 ∧ k = blockOf i j ∧ known.getLsbD k = false ∧
      (frm.bit i j = true ∨ ∃ i' j', f.bit i' j' = true ∧ NextTo i' j' i j) := by
  unfold wanted
  simp only [BitVec.getLsbD_shiftLeft, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
    rowBlocks_spec]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, i, h4, h5⟩
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_or, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', decide_eq_true_eq, sureRow_spec hj, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight] at h5
    obtain ⟨h5, hi, h6⟩ := h5
    have hk : k = blockOf i j := by unfold blockOf; omega
    refine ⟨i, hi, hk, by rw [hk]; simpa [hi] using h6, ?_⟩
    rcases h5 with (((h5 | ⟨_, h5⟩) | h5) | h5) | h5
    · exact Or.inl h5
    · by_cases h0 : i < 1
      · simp [h0] at *
      · exact Or.inr ⟨i - 1, j, h5, Or.inr ⟨rfl, by omega⟩⟩
    · exact Or.inr ⟨1 + i, j, h5, Or.inr ⟨rfl, by omega⟩⟩
    · by_cases h0 : j = 0
      · simp [h0] at h5
      · rw [ite_eq_right h0] at h5
        exact Or.inr ⟨i, j - 1, h5, Or.inl ⟨rfl, by omega⟩⟩
    · by_cases h0 : j < 63
      · rw [ite_eq_left h0] at h5
        exact Or.inr ⟨i, j + 1, h5, Or.inl ⟨rfl, by omega⟩⟩
      · simp [h0] at h5
  · rintro ⟨i, hi, hk, hn, h5⟩
    have hk' : k - j / 8 * 8 = i / 8 := by unfold blockOf at hk; omega
    refine ⟨⟨by unfold blockOf at hk; omega, by unfold blockOf at hk; omega⟩, by omega, i, hk'.symm, ?_⟩
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_or, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', decide_eq_true_eq, sureRow_spec hj, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    refine ⟨?_, hi, by rw [← hk]; simp [hn]⟩
    rcases h5 with h5 | ⟨i', j', h5, ⟨rfl, h6 | h6⟩ | ⟨rfl, h6 | h6⟩⟩
    · exact Or.inl (Or.inl (Or.inl (Or.inl h5)))
    · refine Or.inl (Or.inr ?_)
      rw [ite_eq_right (show ¬ j = 0 by omega), show j - 1 = j' by omega]; exact h5
    · refine Or.inr ?_
      rw [ite_eq_left (show j < 63 by have := (Rows.bit_lt h5).2; omega), show j + 1 = j' by omega]; exact h5
    · refine Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨hi, decide_eq_false (show ¬ i < 1 by omega)⟩, ?_⟩)))
      rw [show i - 1 = i' by omega]; exact h5
    · refine Or.inl (Or.inl (Or.inr ?_))
      rw [show 1 + i = i' by omega]; exact h5

theorem foldl_or_spec (g : Nat → Row) (k : Nat) : ∀ (l : List Nat) (x : Row),
    (l.foldl (fun x j => x ||| g j) x).getLsbD k = true ↔ x.getLsbD k = true ∨ ∃ j ∈ l, (g j).getLsbD k = true
  | [], x => by simp
  | j :: l, x => by
    rw [List.foldl_cons, foldl_or_spec g k l]
    simp only [BitVec.getLsbD_or, Bool.or_eq_true, List.mem_cons]
    constructor
    · rintro ((h | h) | ⟨m, hm, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨j, Or.inl rfl, h⟩
      · exact Or.inr ⟨m, Or.inr hm, h⟩
    · rintro (h | ⟨m, rfl | hm, h⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨m, hm, h⟩

/-- `count` and `pass` are right in the blocks that are known, and `pass` has all cells of the others.
`cnt` and `pas` are the cells of the tile that count and that connect -/
structure Knows (cnt pas : Nat → Nat → Bool) (known : Row) (count pass : Rows) : Prop where
  counts : ∀ i j, i < 64 → j < 64 → known.getLsbD (blockOf i j) = true → count.bit i j = cnt i j
  passes : ∀ i j, i < 64 → j < 64 → known.getLsbD (blockOf i j) = true → pass.bit i j = pas i j
  rest : ∀ i j, i < 64 → j < 64 → known.getLsbD (blockOf i j) = false → pass.bit i j = true

/-- What the flood fill needs from `tile_start` and `tile_blocks`: if it asks for blocks that it was not given since
`tile_start`, then it gets all of those and maybe others, with the right cells, and nothing else is changed -/
structure Asker.Ok (o : Asker) (cnt pas : Nat → Nat → Bool) where
  /-- the blocks that were given since `tile_start` -/
  given : o.σ → Row
  start : ∀ k, (given o.start).getLsbD k = false
  all : ∀ s want count pass, (∀ k, want.getLsbD k = true → (given s).getLsbD k = false) →
    ∀ k, want.getLsbD k = true → (o.ask s want count pass).1.getLsbD k = true
  only : ∀ s want count pass, (∀ k, want.getLsbD k = true → (given s).getLsbD k = false) →
    ∀ k, (given (o.ask s want count pass).2.2.2).getLsbD k = true →
      (given s).getLsbD k = true ∨ (o.ask s want count pass).1.getLsbD k = true
  right : ∀ s want count pass, (∀ k, want.getLsbD k = true → (given s).getLsbD k = false) →
    ∀ i j, i < 64 → j < 64 → (o.ask s want count pass).1.getLsbD (blockOf i j) = true →
      (o.ask s want count pass).2.1.bit i j = cnt i j ∧ (o.ask s want count pass).2.2.1.bit i j = pas i j
  same : ∀ s want count pass, (∀ k, want.getLsbD k = true → (given s).getLsbD k = false) →
    ∀ i j, i < 64 → j < 64 → (o.ask s want count pass).1.getLsbD (blockOf i j) = false →
      (o.ask s want count pass).2.1.bit i j = count.bit i j ∧ (o.ask s want count pass).2.2.1.bit i j = pass.bit i j

/-- the cells that a fill can go through: those that connect and were not reached before -/
def Free (pas : Nat → Nat → Bool) (vis : Rows) (i j : Nat) : Prop := i < 64 ∧ j < 64 ∧ pas i j = true ∧ vis.bit i j = false

theorem bit_make {g : Nat → Row} {i j : Nat} (hj : j < 64) : (Rows.make g).bit i j = (g j).getLsbD i := by
  unfold Rows.bit; rw [Rows.row_make, ite_eq_left hj]

/-- what is right after a fill: the new cells `f` are those that are connected to `frm` through free cells of the tile, and
what is known about the tile is right and has all of these and what is next to them -/
structure FilledOk (cnt pas : Nat → Nat → Bool) (vis frm : Rows) (known : Row) (r : Filled) : Prop where
  knows : Knows cnt pas r.known r.count r.pass
  more : ∀ k, known.getLsbD k = true → r.known.getLsbD k = true
  cells : ∀ i j, r.f.bit i j = true ↔ Conn (Free pas vis) (fun i j => frm.bit i j = true) i j
  known : ∀ i j, r.f.bit i j = true → r.known.getLsbD (blockOf i j) = true

/-- **A fill of a tile finds exactly the cells that are connected to its start inside of the tile**, through cells that
connect and were not reached before. What it knows about the tile stays right. -/
theorem fillLoop_spec {o : Asker} {cnt pas : Nat → Nat → Bool} (ok : o.Ok cnt pas) {vis frm : Rows}
    (known : Row) (count pass f : Rows) (sc : Option o.σ) (r : Filled)
    (h : fillLoop o vis frm known count pass f sc = some r)
    (hk : Knows cnt pas known count pass)
    (hf : ∀ i j, f.bit i j = true → Conn (Free pas vis) (fun i j => frm.bit i j = true) i j)
    (hs : ∀ k, (ok.given (sc.getD o.start)).getLsbD k = true → known.getLsbD k = true) :
    FilledOk cnt pas vis frm known r := by
  refine fillLoop.partial_correctness o vis frm (fun known count pass f sc r => Knows cnt pas known count pass →
    (∀ i j, f.bit i j = true → Conn (Free pas vis) (fun i j => frm.bit i j = true) i j) →
    (∀ k, (ok.given (sc.getD o.start)).getLsbD k = true → known.getLsbD k = true) →
    FilledOk cnt pas vis frm known r) ?_ known count pass f sc r h hk hf hs
  clear h hk hf hs known count pass f sc r
  intro loop ih known count pass f sc r h hk hf hs
  dsimp only at h
  generalize hopn : (Rows.make fun j => pass.row j &&& ~~~(vis.row j) &&& sureRow known j) = opn at h
  generalize hf0 : (Rows.make fun j => span (f.row j ||| frm.row j) (opn.row j)) = f0 at h
  obtain ⟨f1, h1, h⟩ := Option.bind_eq_some_iff.1 h
  -- the open cells are the free ones in the known blocks
  have open_iff : ∀ i j, opn.bit i j = true ↔ Free pas vis i j ∧ known.getLsbD (blockOf i j) = true := by
    intro i j
    constructor
    · intro hb
      obtain ⟨hi, hj⟩ := Rows.bit_lt hb
      rw [← hopn, bit_make hj] at hb
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, Bool.and_eq_true, sureRow_spec hj, hi, decide_true, true_and,
        Bool.not_eq_true'] at hb
      obtain ⟨⟨h1, h2⟩, h3⟩ := hb
      exact ⟨⟨hi, hj, by rw [← hk.passes i j hi hj h3]; exact h1, h2⟩, h3⟩
    · rintro ⟨⟨hi, hj, h1, h2⟩, h3⟩
      rw [← hopn, bit_make hj]
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, Bool.and_eq_true, sureRow_spec hj, hi, decide_true, true_and,
        Bool.not_eq_true']
      exact ⟨⟨by rw [← hk.passes i j hi hj h3] at h1; exact h1, h2⟩, h3⟩
  let C := Conn (Free pas vis) (fun i j => frm.bit i j = true)
  have hC : ∀ i j i' j', C i j → NextTo i j i' j' → opn.bit i' j' = true → C i' j' :=
    fun i j i' j' hc hn ho => hc.step hn ((open_iff i' j').1 ho).1
  have f0_iff : ∀ i j, j < 64 → f0.bit i j = (span (f.row j ||| frm.row j) (opn.row j)).getLsbD i := by
    intro i j hj; rw [← hf0, bit_make hj]
  have k0 : Keeps opn f0 C f0 := by
    refine ⟨fun i j hb => ?_, fun _ _ h => h, fun i i' j hb hn hm => ?_⟩
    · obtain ⟨hi, hj⟩ := Rows.bit_lt hb
      rw [f0_iff i j hj] at hb
      refine span_sound (C := fun i => C i j) (fun k h2 h3 => ?_) (fun k k' h2 h3 h4 => ?_) hb
      · rw [BitVec.getLsbD_or, Bool.or_eq_true] at h2
        rcases h2 with h2 | h2
        · exact hf k j h2
        · exact Conn.base h2 ((open_iff k j).1 h3).1
      · exact hC k j k' j h2 (Or.inr ⟨rfl, h3⟩) h4
    · obtain ⟨hi, hj⟩ := Rows.bit_lt hb
      rw [f0_iff _ j hj] at *
      exact span_closed hb hn hm
  obtain ⟨k1, c1⟩ := spread_spec hC f0 f1 h1 k0
  -- the cells of the start that are open are in there
  have from1 : ∀ i j, frm.bit i j = true → opn.bit i j = true → f1.bit i j = true := by
    intro i j h2 h3
    obtain ⟨hi, hj⟩ := Rows.bit_lt h2
    refine k1.mono i j ?_
    rw [f0_iff i j hj, span_spec]
    refine ⟨i, by rw [BitVec.getLsbD_or, Bool.or_eq_true]; exact Or.inr h2, fun k h4 h5 => ?_⟩
    obtain rfl : k = i := by omega
    exact h3
  -- if everything that is touched is known then that is all
  have finish : (∀ i j, i < 64 → j < 64 → (frm.bit i j = true ∨ ∃ i' j', f1.bit i' j' = true ∧ NextTo i' j' i j) →
      known.getLsbD (blockOf i j) = true) → r = ⟨known, count, pass, f1⟩ →
      FilledOk cnt pas vis frm known r := by
    rintro ht rfl
    have all : ∀ i j, C i j → f1.bit i j = true := by
      intro i j hc
      induction hc with
      | base h2 h3 => exact from1 _ _ h2 ((open_iff _ _).2 ⟨h3, ht _ _ h3.1 h3.2.1 (Or.inl h2)⟩)
      | step _ h3 h4 ih => exact c1 _ _ _ _ ih h3 ((open_iff _ _).2 ⟨h4, ht _ _ h4.1 h4.2.1 (Or.inr ⟨_, _, ih, h3⟩)⟩)
    have some_known : ∀ i j, f1.bit i j = true → known.getLsbD (blockOf i j) = true := by
      intro i j hb
      have hl := Rows.bit_lt hb
      have hc := k1.sound i j hb
      cases hc with
      | base h2 h3 => exact ht _ _ hl.1 hl.2 (Or.inl h2)
      | step h2 h3 h4 => exact ht _ _ hl.1 hl.2 (Or.inr ⟨_, _, all _ _ h2, h3⟩)
    exact ⟨hk, fun _ h => h, fun i j => ⟨k1.sound i j, all i j⟩, some_known⟩
  split at h
  · rename_i h0
    refine finish (fun i j hi hj _ => ?_) (Option.some.inj h).symm
    have := congrArg (fun r : Row => r.getLsbD (blockOf i j)) h0
    have hb : blockOf i j < 64 := by unfold blockOf; omega
    simpa [hb] using this
  · have want_iff : ∀ k, ((List.range 64).foldl (fun want j => want ||| wanted known frm f1 j) 0).getLsbD k = true ↔
        ∃ i j, i < 64 ∧ j < 64 ∧ k = blockOf i j ∧ known.getLsbD k = false ∧
          (frm.bit i j = true ∨ ∃ i' j', f1.bit i' j' = true ∧ NextTo i' j' i j) := by
      intro k
      rw [foldl_or_spec]
      constructor
      · rintro (h2 | ⟨j, hj, h2⟩)
        · simp at h2
        · have hj := List.mem_range.1 hj
          obtain ⟨i, hi, h3⟩ := (wanted_spec hj).1 h2
          exact ⟨i, j, hi, hj, h3⟩
      · rintro ⟨i, j, hi, hj, h3⟩
        exact Or.inr ⟨j, List.mem_range.2 hj, (wanted_spec hj).2 ⟨i, hi, h3⟩⟩
    generalize (List.range 64).foldl (fun want j => want ||| wanted known frm f1 j) 0 = want at h want_iff
    split at h
    · rename_i h0
      refine finish (fun i j hi hj ht => ?_) (Option.some.inj h).symm
      apply Classical.byContradiction
      intro hn
      have := (want_iff (blockOf i j)).2 ⟨i, j, hi, hj, rfl, by simpa using hn, ht⟩
      rw [h0] at this
      simp at this
    · have hw : ∀ k, want.getLsbD k = true → (ok.given (sc.getD o.start)).getLsbD k = false := by
        intro k h2
        obtain ⟨_, _, _, _, _, h3, _⟩ := (want_iff k).1 h2
        apply Classical.byContradiction
        intro h4
        rw [hs k (by simpa using h4)] at h3
        cases h3
      generalize sc.getD o.start = s at *
      have right := ok.right s want count pass hw
      have same := ok.same s want count pass hw
      have only := ok.only s want count pass hw
      generalize o.ask s want count pass = a at *
      have := ih _ _ _ _ _ r h ?_ k1.sound ?_
      · exact { this with more := fun k h2 => this.more k (by rw [BitVec.getLsbD_or, h2]; rfl) }
      · constructor
        · intro i j hi hj h2
          by_cases h3 : a.1.getLsbD (blockOf i j) = true
          · exact (right i j hi hj h3).1
          · have h3 := Bool.eq_false_iff.2 h3
            rw [(same i j hi hj h3).1]
            rw [BitVec.getLsbD_or, h3, Bool.or_false] at h2
            exact hk.counts i j hi hj h2
        · intro i j hi hj h2
          by_cases h3 : a.1.getLsbD (blockOf i j) = true
          · exact (right i j hi hj h3).2
          · have h3 := Bool.eq_false_iff.2 h3
            rw [(same i j hi hj h3).2]
            rw [BitVec.getLsbD_or, h3, Bool.or_false] at h2
            exact hk.passes i j hi hj h2
        · intro i j hi hj h2
          rw [BitVec.getLsbD_or, Bool.or_eq_false_iff] at h2
          rw [(same i j hi hj h2.2).2]
          exact hk.rest i j hi hj h2.1
      · intro k h2
        rw [BitVec.getLsbD_or, Bool.or_eq_true]
        rcases only k h2 with h2 | h2
        · exact Or.inl (hs k h2)
        · exact Or.inr h2

end MeasureProof
