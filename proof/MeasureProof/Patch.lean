import MeasureProof.Fill

/-! # The flood fill over all tiles, with several workers

This follows `fill_tile` and `worker` in measure.c for one measurement. Everything under the lock is one step here, and the
work between the two locks of `fill_tile` belongs to the second step (`finish`): the tile is `running` in between, so no
other worker reads or writes more of it than `in`. The steps of different workers can come in any order.

`count_correct` is the result: whenever no tile is waiting and no worker is busy (`p->done`), and the measurement did not
stop at `MAX_CELLS`, `count` is the number of cells that count among those connected to the start. -/

namespace MeasureProof

/-- the sides of a tile, `enum { NORTH, SOUTH, WEST, EAST }`: cell `n` along side `k` -/
def side (k n : Nat) : Nat × Nat := if k = 0 then (n, 0) else if k = 1 then (n, 63) else if k = 2 then (0, n) else (63, n)

/-- `DX` and `DZ` -/
def DX (k : Nat) : Int := if k = 2 then -1 else if k = 3 then 1 else 0
def DZ (k : Nat) : Int := if k = 0 then -1 else if k = 1 then 1 else 0

/-- `Tile` in measure.c, without its place -/
structure TileS where
  queued : Bool := false
  running : Bool := false
  ready : Bool := false
  known : Row := 0
  inn : Nat → Row := fun _ => 0
  count : Rows := Rows.zero
  pass : Rows := Rows.zero
  vis : Rows := Rows.zero

/-- a call of `fill_tile` between its two locks: the tile, what was in `in`, and the cell `sx sz` for the first one -/
structure Job where
  tx : Int
  tz : Int
  inn : Nat → Row
  seed : Option (Nat × Nat)

/-- `Patch` in measure.c. `p->busy` is the number of jobs, `p->qn` the length of the queue -/
structure Patch where
  tiles : Int → Int → Option TileS
  queue : List (Int × Int)
  jobs : List Job
  count : Nat
  capped : Bool

/-- `p->done` -/
def Patch.done (p : Patch) : Prop := p.jobs = [] ∧ p.queue = []

/-- `t` is now the tile at `tx tz` -/
def Patch.put (p : Patch) (tx tz : Int) (t : TileS) : Patch :=
  { p with tiles := fun x z => if x = tx ∧ z = tz then some t else p.tiles x z }

/-- `tile_at`: a tile that is not there yet is all zeros -/
def Patch.tileAt (p : Patch) (tx tz : Int) : TileS := (p.tiles tx tz).getD {}

/-- `enqueue` -/
def Patch.enqueue (p : Patch) (tx tz : Int) : Patch :=
  { p.put tx tz { p.tileAt tx tz with queued := true } with queue := p.queue ++ [(tx, tz)] }

/-- column `i` of some rows, a bit per row -/
def column (f : Rows) (i : Nat) : Row := (List.range 64).foldl (fun r j => r ||| ((f.row j >>> i) &&& (1 : Row)) <<< j) 0

/-- the cells of `f` along side `k`: `out[k]` -/
def along (f : Rows) (k : Nat) : Row := if k = 0 then f.row 0 else if k = 1 then f.row 63 else if k = 2 then column f 0 else column f 63

/-- `from`: the cells that the fill goes on from -/
def fromRows (inn : Nat → Row) (seed : Option (Nat × Nat)) : Rows := Rows.make fun j =>
  ((inn 2 >>> j) &&& (1 : Row)) ||| (((inn 3 >>> j) &&& (1 : Row)) <<< 63) ||| (if j = 0 then inn 0 else 0) ||| (if j = 63 then inn 1 else 0) |||
    (match seed with | some (sx, sz) => if j = sz then (1 : Row) <<< sx else 0 | none => 0)

/-- `__builtin_popcountll` -/
def popcount (r : Row) : Nat := (List.range 64).countP r.getLsbD

/-- all bits 1: `memset(t->pass, 255, ...)` -/
def Rows.ones : Rows := Rows.make fun _ => 0xffffffffffffffff

/-- `MAX_CELLS` -/
def maxCells : Nat := 300000000

/-- hands the cells `out` on side `k` of the tile `tx tz` to the tile there: the body of `for (int k = 0; k < 4; k++)` -/
def handOver (tx tz : Int) (f : Rows) (p : Patch) (k : Nat) : Patch :=
  let out := along f k
  if out = 0 then p
  else
    let ox := tx + DX k
    let oz := tz + DZ k
    let o := p.tileAt ox oz
    let p := p.put ox oz o
    let out := if o.ready && !o.running then out &&& (along o.pass (k ^^^ 1) &&& ~~~(along o.vis (k ^^^ 1))) else out
    if out = 0 then p
    else
      let o := { o with inn := fun n => if n = k ^^^ 1 then o.inn n ||| out else o.inn n }
      let p := p.put ox oz o
      if !o.queued && !o.running then p.enqueue ox oz else p

/-- `t->pass` when the work on a tile starts -/
def TileS.pass0 (t : TileS) : Rows := if t.ready then t.pass else Rows.ones

/-- the second locked part of `fill_tile`, for a job whose fill gave `r` -/
def finish (p : Patch) (j : Job) (jobs : List Job) (r : Filled) : Patch :=
  let t := p.tileAt j.tx j.tz
  let n := (List.range 64).foldl (fun n i => n + popcount (r.f.row i &&& r.count.row i)) 0
  let t := { t with running := false, ready := true, known := r.known, count := r.count, pass := r.pass,
                    vis := Rows.make fun i => t.vis.row i ||| r.f.row i }
  let p := { p.put j.tx j.tz t with jobs := jobs, count := p.count + n }
  let p := if p.count ≥ maxCells then { p with capped := true, queue := [] } else p
  if p.capped then p
  else
    let p := [0, 1, 2, 3].foldl (handOver j.tx j.tz r.f) p
    let t := p.tileAt j.tx j.tz
    if (t.inn 0 ||| t.inn 1 ||| t.inn 2 ||| t.inn 3) ≠ 0 && !t.queued then p.enqueue j.tx j.tz else p

/-- What the steps of the workers do. `asker tx tz` stands for `tile_start` and `tile_blocks` for that tile -/
inductive Step (asker : Int → Int → Asker) : Patch → Patch → Prop
  /-- a worker takes the first tile of the queue, up to where `fill_tile` gives back the lock -/
  | take (p : Patch) (tx tz : Int) (q : List (Int × Int)) : p.queue = (tx, tz) :: q →
      Step asker p
        { p.put tx tz { p.tileAt tx tz with inn := fun _ => 0, queued := false, running := true } with
          queue := q, jobs := ⟨tx, tz, (p.tileAt tx tz).inn, none⟩ :: p.jobs }
  /-- a worker is done with its tile -/
  | finish (p : Patch) (a b : List Job) (j : Job) (r : Filled) : p.jobs = a ++ j :: b →
      fillLoop (asker j.tx j.tz) (p.tileAt j.tx j.tz).vis (fromRows j.inn j.seed) (p.tileAt j.tx j.tz).known
        (p.tileAt j.tx j.tz).count (p.tileAt j.tx j.tz).pass0 Rows.zero none = some r →
      Step asker p (MeasureProof.finish p j (a ++ b) r)

/-- the measurement right after `start`: the tile with the cell `x z` is being filled from there -/
def startPatch (x z : Int) : Patch where
  tiles := fun tx tz => if tx = x / 64 ∧ tz = z / 64 then some { running := true } else none
  queue := []
  jobs := [⟨x / 64, z / 64, fun _ => 0, some ((x % 64).toNat, (z % 64).toNat)⟩]
  count := 0
  capped := false

/-- everything that can happen from there -/
inductive Runs (asker : Int → Int → Asker) (x z : Int) : Patch → Prop
  | start : Runs asker x z (startPatch x z)
  | step {p p'} : Runs asker x z p → Step asker p p' → Runs asker x z p'

/-- two cells side by side in the world -/
def Beside (x z x' z' : Int) : Prop := (x = x' ∧ (z + 1 = z' ∨ z' + 1 = z)) ∨ (z = z' ∧ (x + 1 = x' ∨ x' + 1 = x))

/-- the patch: the cells that can be reached from the start by going from cell to cell through cells that connect -/
inductive InPatch (pas : Int → Int → Bool) (x0 z0 : Int) : Int → Int → Prop
  | start : pas x0 z0 = true → InPatch pas x0 z0 x0 z0
  | step {x z x' z'} : InPatch pas x0 z0 x z → Beside x z x' z' → pas x' z' = true → InPatch pas x0 z0 x' z'

/-- the tiles that the fill can come to: the one with the start, and those with a cell of the patch or a cell beside one -/
def Touched (pas : Int → Int → Bool) (x0 z0 tx tz : Int) : Prop :=
  (tx = x0 / 64 ∧ tz = z0 / 64) ∨ ∃ x z x' z', InPatch pas x0 z0 x z ∧ Beside x z x' z' ∧ x' / 64 = tx ∧ z' / 64 = tz

/-! ## Bits of the helpers -/

theorem one_bit (n : Nat) : (1 : Row).getLsbD n = decide (n = 0) := by
  by_cases h : n = 0
  · subst h; rfl
  · by_cases hn : n < 64
    · have := (by decide +kernel : ∀ n : Fin 64, (1 : Row).getLsbD n.val = decide (n.val = 0)) ⟨n, hn⟩
      exact this
    · rw [BitVec.getLsbD_of_ge _ _ (by omega)]; simp [h]

theorem no_bit (n : Nat) : (0 : Row).getLsbD n = false := by simp

theorem column_spec (f : Rows) (i n : Nat) : (column f i).getLsbD n = f.bit i n := by
  rw [Bool.eq_iff_iff]
  unfold column
  rw [foldl_or_spec]
  constructor
  · rintro (h | ⟨j, hj, h⟩)
    · simp at h
    · simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, one_bit, Bool.and_eq_true,
        Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at h
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
      obtain rfl : n = j := by omega
      rw [h4] at h3
      exact h3
  · intro h
    have hl := Rows.bit_lt h
    refine Or.inr ⟨n, List.mem_range.2 hl.2, ?_⟩
    simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, one_bit, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
    exact ⟨⟨hl.2, by omega⟩, by rw [Nat.sub_self]; exact h, by omega⟩

theorem along_spec (f : Rows) {k : Nat} (hk : k < 4) (n : Nat) :
    (along f k).getLsbD n = f.bit (side k n).1 (side k n).2 := by
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> simp [along, side, column_spec, Rows.bit]

theorem fromRows_spec (inn : Nat → Row) (seed : Option (Nat × Nat)) {i j : Nat} (hi : i < 64) (hj : j < 64) :
    (fromRows inn seed).bit i j = true ↔
      (∃ k n, k < 4 ∧ (inn k).getLsbD n = true ∧ side k n = (i, j)) ∨ seed = some (i, j) := by
  unfold fromRows
  rw [bit_make hj]
  simp only [BitVec.getLsbD_or, Bool.or_eq_true, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, one_bit, Bool.and_eq_true,
    decide_eq_true_eq, BitVec.getLsbD_shiftLeft, Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · rintro ((((⟨h1, h2⟩ | ⟨⟨h0, h1⟩, h2, h3⟩) | h) | h) | h)
    · refine Or.inl ⟨2, j, by omega, ?_, by simp [side, h2]⟩
      rw [h2] at h1; exact h1
    · refine Or.inl ⟨3, j, by omega, ?_, by simp [side]; omega⟩
      rw [h3] at h2; exact h2
    · by_cases h0 : j = 0
      · rw [ite_eq_left h0] at h
        exact Or.inl ⟨0, i, by omega, h, by simp [side, h0]⟩
      · simp [h0] at h
    · by_cases h0 : j = 63
      · rw [ite_eq_left h0] at h
        exact Or.inl ⟨1, i, by omega, h, by simp [side, h0]⟩
      · simp [h0] at h
    · right
      cases seed with
      | none => simp at h
      | some p =>
        obtain ⟨sx, sz⟩ := p
        dsimp only at h
        by_cases h0 : j = sz
        · rw [ite_eq_left h0, BitVec.getLsbD_shiftLeft, one_bit] at h
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at h
          rw [h0, show i = sx by omega]
        · simp [h0] at h
  · rintro (⟨k, n, hk, h, hs⟩ | h)
    · have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> simp [side] at hs <;> obtain ⟨h1, h2⟩ := hs
      · refine Or.inl (Or.inl (Or.inr ?_))
        rw [ite_eq_left h2.symm, ← h1]; exact h
      · refine Or.inl (Or.inr ?_)
        rw [ite_eq_left h2.symm, ← h1]; exact h
      · refine Or.inl (Or.inl (Or.inl (Or.inl ⟨?_, h1.symm⟩)))
        rw [← h1, ← h2]; exact h
      · refine Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨hi, by omega⟩, ?_, by omega⟩)))
        rw [← h1, ← h2]; exact h
    · right
      rw [h]
      simp only [ite_true, BitVec.getLsbD_shiftLeft, one_bit, hi]
      simp

theorem tileAt_put (p : Patch) (tx tz x z : Int) (t : TileS) :
    (p.put tx tz t).tileAt x z = if x = tx ∧ z = tz then t else p.tileAt x z := by
  unfold Patch.tileAt Patch.put
  dsimp only
  by_cases h : x = tx ∧ z = tz <;> simp [h]

/-! ## What stays true during the fill

A cell of the world is given here by its tile and its place in there. -/

/-- cell `(i, j)` of tile `tx tz`, in the world -/
def cx (tx : Int) (i : Nat) : Int := 64 * tx + i

/-- `f` for the cells of a tile -/
def tileOf (f : Int → Int → Bool) (tx tz : Int) (i j : Nat) : Bool := f (cx tx i) (cx tz j)

/-- cells that are waiting to be looked at: from `in`, or from what a worker is busy with -/
def Patch.Waiting (p : Patch) (tx tz : Int) (i j : Nat) : Prop :=
  (fromRows (p.tileAt tx tz).inn none).bit i j = true ∨
    ∃ job ∈ p.jobs, job.tx = tx ∧ job.tz = tz ∧ (fromRows job.inn job.seed).bit i j = true

/-- two cells side by side, in the same tile or across side `k` of the first one -/
def Next (tx tz : Int) (i j : Nat) (tx' tz' : Int) (i' j' : Nat) : Prop :=
  (tx' = tx ∧ tz' = tz ∧ NextTo i j i' j') ∨
    ∃ k n, k < 4 ∧ n < 64 ∧ tx' = tx + DX k ∧ tz' = tz + DZ k ∧ (i, j) = side k n ∧ (i', j') = side (k ^^^ 1) n

/-- the cells that a tile hands over to the sides in `ks` -/
def Handing (tx tz : Int) (f : Rows) (ks : List Nat) (tx' tz' : Int) (i' j' : Nat) : Prop :=
  ∃ k ∈ ks, ∃ n, n < 64 ∧ tx' = tx + DX k ∧ tz' = tz + DZ k ∧ (i', j') = side (k ^^^ 1) n ∧ (along f k).getLsbD n = true

/-- The invariant. `E` are cells that are being handed over, and `X` a tile that may have to be put into the queue -/
structure Inv (cnt pas : Int → Int → Bool) (x0 z0 : Int) (E : Int → Int → Nat → Nat → Prop) (X : Int → Int → Prop)
    (p : Patch) : Prop where
  knows : ∀ tx tz, Knows (tileOf cnt tx tz) (tileOf pas tx tz) (p.tileAt tx tz).known (p.tileAt tx tz).count (p.tileAt tx tz).pass0
  visKnown : ∀ tx tz i j, (p.tileAt tx tz).vis.bit i j = true → (p.tileAt tx tz).known.getLsbD (blockOf i j) = true
  visSound : ∀ tx tz i j, (p.tileAt tx tz).vis.bit i j = true → InPatch pas x0 z0 (cx tx i) (cx tz j)
  waitSound : ∀ tx tz i j, i < 64 → j < 64 → p.Waiting tx tz i j ∨ E tx tz i j → tileOf pas tx tz i j = true →
    InPatch pas x0 z0 (cx tx i) (cx tz j)
  closed : ∀ tx tz i j tx' tz' i' j', (p.tileAt tx tz).vis.bit i j = true → Next tx tz i j tx' tz' i' j' → i' < 64 → j' < 64 →
    tileOf pas tx' tz' i' j' = true → (p.tileAt tx' tz').vis.bit i' j' = true ∨ p.Waiting tx' tz' i' j' ∨ E tx' tz' i' j'
  start : ∀ tx tz i j, i < 64 → j < 64 → cx tx i = x0 → cx tz j = z0 →
    (p.tileAt tx tz).vis.bit i j = true ∨ p.Waiting tx tz i j ∨ E tx tz i j
  queuedOr : ∀ tx tz k, k < 4 → (p.tileAt tx tz).inn k ≠ 0 →
    (p.tileAt tx tz).queued = true ∨ (p.tileAt tx tz).running = true ∨ X tx tz
  queued : ∀ tx tz, (p.tileAt tx tz).queued = true ↔ (tx, tz) ∈ p.queue
  queueNodup : p.queue.Nodup
  apart : ∀ tx tz, (p.tileAt tx tz).queued = true → (p.tileAt tx tz).running = false
  running : ∀ tx tz, (p.tileAt tx tz).running = true ↔ (tx, tz) ∈ p.jobs.map fun j => (j.tx, j.tz)
  jobsNodup : (p.jobs.map fun j => (j.tx, j.tz)).Nodup
  counted : ∃ l : List (Int × Int), l.Nodup ∧ p.count = l.length ∧
    ∀ tx tz i j, i < 64 → j < 64 → ((cx tx i, cx tz j) ∈ l ↔ (p.tileAt tx tz).vis.bit i j = true ∧ tileOf cnt tx tz i j = true)

theorem side_lt {k n : Nat} (hn : n < 64) : (side k n).1 < 64 ∧ (side k n).2 < 64 := by
  unfold side; repeat' split
  all_goals simp <;> omega

theorem side_inj {k n m : Nat} (hk : k < 4) (h : side k n = side k m) : n = m := by
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> simpa [side] using h

theorem xor_one {k : Nat} (hk : k < 4) : k ^^^ 1 < 4 := by
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> decide

/-- what `handOver` changes: it adds `out` to one side of `in` of the next tile, and puts that into the queue if `enq` -/
theorem handOver_spec (tx tz : Int) (f : Rows) (p : Patch) (k : Nat) :
    ∃ (out : Row) (enq : Bool), (handOver tx tz f p k).jobs = p.jobs ∧ (handOver tx tz f p k).count = p.count ∧
      (handOver tx tz f p k).capped = p.capped ∧
      (handOver tx tz f p k).queue = (if enq then p.queue ++ [(tx + DX k, tz + DZ k)] else p.queue) ∧
      (∀ x z, (handOver tx tz f p k).tileAt x z = if x = tx + DX k ∧ z = tz + DZ k then
        { p.tileAt x z with
          inn := fun n => if n = k ^^^ 1 then (p.tileAt x z).inn n ||| out else (p.tileAt x z).inn n
          queued := (p.tileAt x z).queued || enq } else p.tileAt x z) ∧
      (enq = true → (p.tileAt (tx + DX k) (tz + DZ k)).queued = false ∧ (p.tileAt (tx + DX k) (tz + DZ k)).running = false) ∧
      (out ≠ 0 → (p.tileAt (tx + DX k) (tz + DZ k)).queued = true ∨ (p.tileAt (tx + DX k) (tz + DZ k)).running = true ∨ enq = true) ∧
      (∀ n, out.getLsbD n = true → (along f k).getLsbD n = true) ∧
      (∀ n, (along f k).getLsbD n = true → out.getLsbD n = true ∨
        ((p.tileAt (tx + DX k) (tz + DZ k)).ready = true ∧
          ((along (p.tileAt (tx + DX k) (tz + DZ k)).pass (k ^^^ 1)).getLsbD n = false ∨
            (along (p.tileAt (tx + DX k) (tz + DZ k)).vis (k ^^^ 1)).getLsbD n = true))) := by
  have or0 : ∀ r : Row, r ||| 0 = r := by intro r; simp
  have same : ∀ t : TileS, { t with inn := fun n => if n = k ^^^ 1 then t.inn n ||| 0 else t.inn n, queued := t.queued || false } = t := by
    intro t
    cases t
    simp
  unfold handOver
  dsimp only
  generalize htx : tx + DX k = ox
  generalize htz : tz + DZ k = oz
  by_cases h0 : along f k = 0
  · rw [ite_eq_left h0]
    refine ⟨0, false, rfl, rfl, rfl, by simp, fun x z => ?_, by simp, by simp, by simp, fun n h => ?_⟩
    · rw [same]; split <;> rfl
    · rw [h0] at h; simp at h
  rw [ite_eq_right h0]
  have hput : ∀ x z, (p.put ox oz (p.tileAt ox oz)).tileAt x z = p.tileAt x z := by
    intro x z
    rw [tileAt_put]
    split
    · rename_i h; rw [h.1, h.2]
    · rfl
  generalize hout : (if (p.tileAt ox oz).ready && !(p.tileAt ox oz).running then
    along f k &&& (along (p.tileAt ox oz).pass (k ^^^ 1) &&& ~~~(along (p.tileAt ox oz).vis (k ^^^ 1))) else along f k) = out
  have o1 : ∀ n, out.getLsbD n = true → (along f k).getLsbD n = true := by
    intro n h
    rw [← hout] at h
    split at h
    · rw [BitVec.getLsbD_and, Bool.and_eq_true] at h; exact h.1
    · exact h
  have o2 : ∀ n, (along f k).getLsbD n = true → out.getLsbD n = true ∨ ((p.tileAt ox oz).ready = true ∧
      ((along (p.tileAt ox oz).pass (k ^^^ 1)).getLsbD n = false ∨ (along (p.tileAt ox oz).vis (k ^^^ 1)).getLsbD n = true)) := by
    intro n h
    have hn : n < 64 := BitVec.lt_of_getLsbD h
    rw [← hout]
    split
    · rename_i hr
      simp only [Bool.and_eq_true] at hr
      by_cases h1 : (along (p.tileAt ox oz).pass (k ^^^ 1)).getLsbD n = true
      · by_cases h2 : (along (p.tileAt ox oz).vis (k ^^^ 1)).getLsbD n = true
        · exact Or.inr ⟨hr.1, Or.inr h2⟩
        · left
          simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, h, h1, Bool.eq_false_iff.2 h2, hn, decide_true, Bool.not_false,
            Bool.and_self]
      · exact Or.inr ⟨hr.1, Or.inl (Bool.eq_false_iff.2 h1)⟩
    · exact Or.inl h
  by_cases h1 : out = 0
  · rw [ite_eq_left h1]
    refine ⟨0, false, rfl, rfl, rfl, by simp; rfl, fun x z => ?_, by simp, by simp, by simp, fun n h => ?_⟩
    · rw [same, hput]; split <;> rfl
    · rcases o2 n h with h | h
      · rw [h1] at h; simp at h
      · exact Or.inr h
  rw [ite_eq_right h1]
  by_cases h2 : (!(p.tileAt ox oz).queued && !(p.tileAt ox oz).running) = true
  · rw [ite_eq_left h2]
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h2
    refine ⟨out, true, rfl, rfl, rfl, by simp; rfl, fun x z => ?_, fun _ => h2, fun _ => Or.inr (Or.inr rfl), o1, o2⟩
    unfold Patch.enqueue
    by_cases h3 : x = ox ∧ z = oz
    · obtain ⟨rfl, rfl⟩ := h3
      show (Patch.put _ _ _ _).tileAt _ _ = _
      simp [tileAt_put]
    · show (Patch.put _ _ _ _).tileAt _ _ = _
      simp [tileAt_put, h3]
  · rw [ite_eq_right h2]
    refine ⟨out, false, rfl, rfl, rfl, by simp; rfl, fun x z => ?_, by simp, fun _ => ?_, o1, o2⟩
    · rw [tileAt_put, hput]
      split
      · rename_i h3; rw [h3.1, h3.2]; simp
      · rfl
    · cases h3 : (p.tileAt ox oz).queued
      · cases h4 : (p.tileAt ox oz).running
        · simp [h3, h4] at h2
        · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl

theorem fromRows_mono {a b : Nat → Row} {seed : Option (Nat × Nat)} {i j : Nat} (hi : i < 64) (hj : j < 64)
    (h : ∀ k n, k < 4 → (a k).getLsbD n = true → (b k).getLsbD n = true) (hb : (fromRows a seed).bit i j = true) :
    (fromRows b seed).bit i j = true := by
  rw [fromRows_spec _ _ hi hj] at *
  rcases hb with ⟨k, n, hk, h1, h2⟩ | hb
  · exact Or.inl ⟨k, n, hk, h k n hk h1, h2⟩
  · exact Or.inr hb

/-- handing over the cells on side `k` keeps the invariant, and then they are not in `E` any more -/
theorem handOver_inv {cnt pas : Int → Int → Bool} {x0 z0 : Int} (hs : pas x0 z0 = true) {tx tz : Int} {f : Rows} {ks : List Nat}
    {X : Int → Int → Prop} {p : Patch} {k : Nat} (hk : k < 4)
    (h : Inv cnt pas x0 z0 (Handing tx tz f (k :: ks)) X p) :
    Inv cnt pas x0 z0 (Handing tx tz f ks) X (handOver tx tz f p k) := by
  obtain ⟨out, enq, jobs, count, _, queue, tile, enq1, enq2, out1, out2⟩ := handOver_spec tx tz f p k
  generalize handOver tx tz f p k = q at *
  have hk1 := xor_one hk
  have same : ∀ x z, (q.tileAt x z).known = (p.tileAt x z).known ∧ (q.tileAt x z).count = (p.tileAt x z).count ∧
      (q.tileAt x z).pass0 = (p.tileAt x z).pass0 ∧ (q.tileAt x z).vis = (p.tileAt x z).vis ∧
      (q.tileAt x z).running = (p.tileAt x z).running := by
    intro x z; rw [tile]; split <;> simp [TileS.pass0]
  -- nothing stops waiting
  have wait : ∀ x z i j, i < 64 → j < 64 → p.Waiting x z i j → q.Waiting x z i j := by
    intro x z i j hi hj hw
    rcases hw with hw | hw
    · left
      refine fromRows_mono hi hj (fun m n _ h1 => ?_) hw
      rw [tile]; split
      · dsimp only; split
        · rw [BitVec.getLsbD_or, h1]; rfl
        · exact h1
      · exact h1
    · right; rw [jobs]; exact hw
  -- and what is new was handed over
  have wait' : ∀ x z i j, i < 64 → j < 64 → q.Waiting x z i j → p.Waiting x z i j ∨ Handing tx tz f (k :: ks) x z i j := by
    intro x z i j hi hj hw
    rcases hw with hw | hw
    · rw [tile] at hw
      by_cases hx : x = tx + DX k ∧ z = tz + DZ k
      · rw [ite_eq_left hx] at hw
        dsimp only at hw
        rw [fromRows_spec _ _ hi hj] at hw
        rcases hw with ⟨m, n, hm, h1, h2⟩ | hw
        · by_cases hmk : m = k ^^^ 1
          · rw [ite_eq_left hmk, BitVec.getLsbD_or, Bool.or_eq_true] at h1
            rcases h1 with h1 | h1
            · exact Or.inl (Or.inl ((fromRows_spec _ _ hi hj).2 (Or.inl ⟨m, n, hm, h1, h2⟩)))
            · exact Or.inr ⟨k, List.mem_cons_self, n, BitVec.lt_of_getLsbD h1, hx.1, hx.2, by rw [← hmk, h2], out1 n h1⟩
          · rw [ite_eq_right hmk] at h1
            exact Or.inl (Or.inl ((fromRows_spec _ _ hi hj).2 (Or.inl ⟨m, n, hm, h1, h2⟩)))
        · cases hw
      · rw [ite_eq_right hx] at hw
        exact Or.inl (Or.inl hw)
    · rw [jobs] at hw; exact Or.inl (Or.inr hw)
  -- every cell that was handed over is waiting now, or there is nothing to do for it
  have handed : ∀ x z i j, i < 64 → j < 64 → tileOf pas x z i j = true → Handing tx tz f (k :: ks) x z i j →
      (q.tileAt x z).vis.bit i j = true ∨ q.Waiting x z i j ∨ Handing tx tz f ks x z i j := by
    intro x z i j hi hj hp hh
    obtain ⟨m, hm, n, hn, rfl, rfl, h1, h2⟩ := hh
    rcases List.mem_cons.1 hm with rfl | hm
    · rcases out2 n h2 with h3 | ⟨hr, h3⟩
      · right; left; left
        rw [tile, ite_eq_left ⟨rfl, rfl⟩, fromRows_spec _ _ hi hj]
        exact Or.inl ⟨m ^^^ 1, n, hk1, by dsimp only; rw [ite_eq_left rfl, BitVec.getLsbD_or, h3, Bool.or_true], h1.symm⟩
      · rw [along_spec _ hk1, along_spec _ hk1, ← h1] at h3
        rcases h3 with h3 | h3
        · exfalso
          have hk := h.knows (tx + DX m) (tz + DZ m)
          have hp0 : (p.tileAt (tx + DX m) (tz + DZ m)).pass0 = (p.tileAt (tx + DX m) (tz + DZ m)).pass := by
            simp [TileS.pass0, hr]
          rw [hp0] at hk
          by_cases h4 : (p.tileAt (tx + DX m) (tz + DZ m)).known.getLsbD (blockOf i j) = true
          · rw [← hk.passes i j hi hj h4, h3] at hp; cases hp
          · rw [hk.rest i j hi hj (Bool.eq_false_iff.2 h4)] at h3; cases h3
        · left; rw [(same _ _).2.2.2.1]; exact h3
    · exact Or.inr (Or.inr ⟨m, hm, n, hn, rfl, rfl, h1, h2⟩)
  constructor
  · intro x z
    obtain ⟨e1, e2, e3, _, _⟩ := same x z
    rw [e1, e2, e3]; exact h.knows x z
  · intro x z i j
    obtain ⟨e1, _, _, e4, _⟩ := same x z
    rw [e1, e4]; exact h.visKnown x z i j
  · intro x z i j
    rw [(same x z).2.2.2.1]; exact h.visSound x z i j
  · intro x z i j hi hj hw
    refine h.waitSound x z i j hi hj ?_
    rcases hw with hw | ⟨m, hm, hw⟩
    · exact wait' x z i j hi hj hw
    · exact Or.inr ⟨m, List.mem_cons_of_mem _ hm, hw⟩
  · intro x z i j x' z' i' j' hv hn hi hj hp
    rw [(same x z).2.2.2.1] at hv
    rcases h.closed x z i j x' z' i' j' hv hn hi hj hp with h1 | h1 | h1
    · left; rw [(same x' z').2.2.2.1]; exact h1
    · exact Or.inr (Or.inl (wait _ _ _ _ hi hj h1))
    · exact handed _ _ _ _ hi hj hp h1
  · intro x z i j hi hj h1 h2
    rcases h.start x z i j hi hj h1 h2 with h3 | h3 | h3
    · left; rw [(same x z).2.2.2.1]; exact h3
    · exact Or.inr (Or.inl (wait _ _ _ _ hi hj h3))
    · exact handed _ _ _ _ hi hj (by unfold tileOf; rw [h1, h2]; exact hs) h3
  · intro x z m hm h1
    rw [(same x z).2.2.2.2]
    rw [tile] at h1 ⊢
    by_cases hx : x = tx + DX k ∧ z = tz + DZ k
    · rw [ite_eq_left hx] at h1 ⊢
      dsimp only at h1 ⊢
      by_cases h2 : (p.tileAt x z).inn m = 0
      · by_cases h3 : out = 0
        · exfalso; apply h1; split
          · rw [h2, h3]; rfl
          · exact h2
        · rcases enq2 h3 with h4 | h4 | h4
          · left; rw [hx.1, hx.2, h4]; rfl
          · right; left; rw [hx.1, hx.2]; exact h4
          · left; rw [h4]; simp
      · rcases h.queuedOr x z m hm h2 with h4 | h4 | h4
        · left; rw [h4]; rfl
        · exact Or.inr (Or.inl h4)
        · exact Or.inr (Or.inr h4)
    · rw [ite_eq_right hx] at h1 ⊢
      exact h.queuedOr x z m hm h1
  · intro x z
    rw [tile, queue]
    by_cases hx : x = tx + DX k ∧ z = tz + DZ k
    · rw [ite_eq_left hx]
      dsimp only
      cases enq
      · simpa using h.queued x z
      · simp [hx.1, hx.2]
    · rw [ite_eq_right hx, h.queued x z]
      cases enq
      · simp
      · simp only [ite_true, List.mem_append, List.mem_singleton, Prod.mk.injEq]
        exact ⟨Or.inl, fun h1 => h1.resolve_right hx⟩
  · rw [queue]
    cases enq
    · simpa using h.queueNodup
    · have := (enq1 rfl).1
      simp only [ite_true]
      rw [List.nodup_append]
      refine ⟨h.queueNodup, by simp, fun a ha b hb hab => ?_⟩
      rw [List.mem_singleton] at hb
      rw [hab, hb] at ha
      rw [(h.queued _ _).2 ha] at this
      cases this
  · intro x z
    rw [(same x z).2.2.2.2, tile]
    by_cases hx : x = tx + DX k ∧ z = tz + DZ k
    · rw [ite_eq_left hx]
      dsimp only
      cases enq
      · simpa using h.apart x z
      · intro _; rw [hx.1, hx.2]; exact (enq1 rfl).2
    · rw [ite_eq_right hx]; exact h.apart x z
  · intro x z
    rw [(same x z).2.2.2.2, jobs]; exact h.running x z
  · rw [jobs]; exact h.jobsNodup
  · obtain ⟨l, h1, h2, h3⟩ := h.counted
    refine ⟨l, h1, by rw [count, h2], fun x z i j hi hj => ?_⟩
    rw [(same x z).2.2.2.1]; exact h3 x z i j hi hj

theorem cx_inj {tx tx' : Int} {i i' : Nat} (hi : i < 64) (hi' : i' < 64) (h : cx tx i = cx tx' i') : tx = tx' ∧ i = i' := by
  unfold cx at h; omega

theorem beside_of_next {tx tz tx' tz' : Int} {i j i' j' : Nat} (h : Next tx tz i j tx' tz' i' j') :
    Beside (cx tx i) (cx tz j) (cx tx' i') (cx tz' j') := by
  unfold Beside cx
  rcases h with ⟨rfl, rfl, h⟩ | ⟨k, n, hk, hn, rfl, rfl, h1, h2⟩
  · unfold NextTo at h; omega
  · have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> simp [side] at h1 h2 <;> simp [DX, DZ] <;> omega

/-- every cell beside another one is in the same tile or across one of the sides -/
theorem next_of_beside {tx tz : Int} {i j : Nat} (hi : i < 64) (hj : j < 64) {x' z' : Int}
    (h : Beside (cx tx i) (cx tz j) x' z') : ∃ tx' tz' i' j', i' < 64 ∧ j' < 64 ∧ x' = cx tx' i' ∧ z' = cx tz' j' ∧
      Next tx tz i j tx' tz' i' j' := by
  unfold Beside cx at h
  rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
  · by_cases h0 : j = 63
    · exact ⟨tx, tz + 1, i, 0, hi, by omega, by unfold cx; omega, by unfold cx; omega,
        Or.inr ⟨1, i, by omega, hi, by simp [DX], by simp [DZ], by simp [side, h0], by simp [side]⟩⟩
    · exact ⟨tx, tz, i, j + 1, hi, by omega, by unfold cx; omega, by unfold cx; omega,
        Or.inl ⟨rfl, rfl, Or.inl ⟨rfl, Or.inl rfl⟩⟩⟩
  · by_cases h0 : j = 0
    · exact ⟨tx, tz - 1, i, 63, hi, by omega, by unfold cx; omega, by unfold cx; omega,
        Or.inr ⟨0, i, by omega, hi, by simp [DX], by simp [DZ]; omega, by simp [side, h0], by simp [side]⟩⟩
    · exact ⟨tx, tz, i, j - 1, hi, by omega, by unfold cx; omega, by unfold cx; omega,
        Or.inl ⟨rfl, rfl, Or.inl ⟨rfl, Or.inr (by omega)⟩⟩⟩
  · by_cases h0 : i = 63
    · exact ⟨tx + 1, tz, 0, j, by omega, hj, by unfold cx; omega, by unfold cx; omega,
        Or.inr ⟨3, j, by omega, hj, by simp [DX], by simp [DZ], by simp [side, h0], by simp [side]⟩⟩
    · exact ⟨tx, tz, i + 1, j, by omega, hj, by unfold cx; omega, by unfold cx; omega,
        Or.inl ⟨rfl, rfl, Or.inr ⟨rfl, Or.inl rfl⟩⟩⟩
  · by_cases h0 : i = 0
    · exact ⟨tx - 1, tz, 63, j, by omega, hj, by unfold cx; omega, by unfold cx; omega,
        Or.inr ⟨2, j, by omega, hj, by simp [DX]; omega, by simp [DZ], by simp [side, h0], by simp [side]⟩⟩
    · exact ⟨tx, tz, i - 1, j, by omega, hj, by unfold cx; omega, by unfold cx; omega,
        Or.inl ⟨rfl, rfl, Or.inr ⟨rfl, Or.inr (by omega)⟩⟩⟩

theorem empty_from {i j : Nat} (h : (fromRows (fun _ => 0) none).bit i j = true) : False := by
  have hl := Rows.bit_lt h
  rw [fromRows_spec _ _ hl.1 hl.2] at h
  rcases h with ⟨_, _, _, h, _⟩ | h
  · simp at h
  · cases h

theorem ones_bit {i j : Nat} (hi : i < 64) (hj : j < 64) : Rows.ones.bit i j = true := by
  unfold Rows.ones; rw [bit_make hj]
  exact (by decide +kernel : ∀ n : Fin 64, (0xffffffffffffffff : Row).getLsbD n.val = true) ⟨i, hi⟩

theorem knows_ones (cnt pas : Nat → Nat → Bool) (count : Rows) : Knows cnt pas 0 count Rows.ones :=
  ⟨fun _ _ _ _ h => by simp at h, fun _ _ _ _ h => by simp at h, fun _ _ hi hj _ => ones_bit hi hj⟩

theorem zero_bit (i j : Nat) : Rows.zero.bit i j = false := by
  unfold Rows.zero Rows.bit; rw [Rows.row_make]; split <;> simp

/-- the invariant holds at the start -/
theorem start_inv {cnt pas : Int → Int → Bool} {x0 z0 : Int} (hs : pas x0 z0 = true) :
    Inv cnt pas x0 z0 (fun _ _ _ _ => False) (fun _ _ => False) (startPatch x0 z0) := by
  have tile : ∀ x z, (startPatch x0 z0).tileAt x z = if x = x0 / 64 ∧ z = z0 / 64 then { running := true } else {} := by
    intro x z; unfold startPatch Patch.tileAt; dsimp only; split <;> rfl
  have vis : ∀ x z, ((startPatch x0 z0).tileAt x z).vis = Rows.zero := by intro x z; rw [tile]; split <;> rfl
  have inn : ∀ x z, ((startPatch x0 z0).tileAt x z).inn = fun _ => 0 := by intro x z; rw [tile]; split <;> rfl
  have queued : ∀ x z, ((startPatch x0 z0).tileAt x z).queued = false := by intro x z; rw [tile]; split <;> rfl
  have seed : ∀ x z i j, i < 64 → j < 64 → (startPatch x0 z0).Waiting x z i j → cx x i = x0 ∧ cx z j = z0 := by
    intro x z i j hi hj hw
    rcases hw with hw | ⟨job, hm, rfl, rfl, hw⟩
    · rw [inn] at hw; exact (empty_from hw).elim
    · obtain rfl := List.mem_singleton.1 hm
      dsimp only at hw ⊢
      rw [fromRows_spec _ _ hi hj] at hw
      rcases hw with ⟨_, _, _, h, _⟩ | h
      · simp at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        unfold cx; omega
  constructor
  · intro x z
    have : ((startPatch x0 z0).tileAt x z).known = 0 ∧ ((startPatch x0 z0).tileAt x z).pass0 = Rows.ones := by
      rw [tile]; split <;> exact ⟨rfl, rfl⟩
    rw [this.1, this.2]; exact knows_ones _ _ _
  · intro x z i j h; rw [vis, zero_bit] at h; cases h
  · intro x z i j h; rw [vis, zero_bit] at h; cases h
  · intro x z i j hi hj hw _
    obtain ⟨h1, h2⟩ := seed x z i j hi hj (hw.resolve_right id)
    rw [h1, h2]; exact InPatch.start hs
  · intro x z i j _ _ _ _ h; rw [vis, zero_bit] at h; cases h
  · intro x z i j hi hj h1 h2
    right; left; right
    refine ⟨_, List.mem_singleton.2 rfl, ?_, ?_, ?_⟩
    · dsimp only; unfold cx at h1; omega
    · dsimp only; unfold cx at h2; omega
    · dsimp only; rw [fromRows_spec _ _ hi hj]
      right; unfold cx at h1 h2
      simp only [Option.some.injEq, Prod.mk.injEq]; omega
  · intro x z k _ h; rw [inn] at h; exact absurd rfl h
  · intro x z; rw [queued]; simp [startPatch]
  · simp [startPatch]
  · intro x z h; rw [queued] at h; cases h
  · intro x z; rw [tile]; simp only [startPatch, List.map_cons, List.map_nil, List.mem_singleton, Prod.mk.injEq]
    split <;> simp_all
  · simp [startPatch]
  · refine ⟨[], List.nodup_nil, rfl, fun x z i j _ _ => ?_⟩
    rw [vis, zero_bit]; simp

/-- a worker taking a tile keeps the invariant -/
theorem take_inv {cnt pas : Int → Int → Bool} {x0 z0 : Int} {p : Patch} {tx tz : Int} {q : List (Int × Int)}
    (hq : p.queue = (tx, tz) :: q) (h : Inv cnt pas x0 z0 (fun _ _ _ _ => False) (fun _ _ => False) p) :
    Inv cnt pas x0 z0 (fun _ _ _ _ => False) (fun _ _ => False)
      { p.put tx tz { p.tileAt tx tz with inn := fun _ => 0, queued := false, running := true } with
        queue := q, jobs := ⟨tx, tz, (p.tileAt tx tz).inn, none⟩ :: p.jobs } := by
  generalize hp : ({ p.put tx tz { p.tileAt tx tz with inn := fun _ => 0, queued := false, running := true } with
        queue := q, jobs := ⟨tx, tz, (p.tileAt tx tz).inn, none⟩ :: p.jobs } : Patch) = p'
  have tile : ∀ x z, p'.tileAt x z = if x = tx ∧ z = tz then
      { p.tileAt tx tz with inn := fun _ => 0, queued := false, running := true } else p.tileAt x z := by
    intro x z; rw [← hp]; exact tileAt_put p tx tz x z _
  have jobs : p'.jobs = ⟨tx, tz, (p.tileAt tx tz).inn, none⟩ :: p.jobs := by rw [← hp]
  have queue : p'.queue = q := by rw [← hp]
  have count : p'.count = p.count := by rw [← hp]; rfl
  have hmem : (tx, tz) ∈ p.queue := by rw [hq]; exact List.mem_cons_self
  have hnd : (tx, tz) ∉ q ∧ q.Nodup := by have := h.queueNodup; rw [hq] at this; exact List.nodup_cons.1 this
  have idle : (p.tileAt tx tz).running = false := h.apart _ _ ((h.queued _ _).2 hmem)
  have same : ∀ x z, (p'.tileAt x z).known = (p.tileAt x z).known ∧ (p'.tileAt x z).count = (p.tileAt x z).count ∧
      (p'.tileAt x z).pass0 = (p.tileAt x z).pass0 ∧ (p'.tileAt x z).vis = (p.tileAt x z).vis := by
    intro x z; rw [tile]; split
    · rename_i hx; rw [hx.1, hx.2]; simp [TileS.pass0]
    · simp
  have wait : ∀ x z i j, p'.Waiting x z i j ↔ p.Waiting x z i j := by
    intro x z i j
    unfold Patch.Waiting
    rw [tile, jobs]
    by_cases hx : x = tx ∧ z = tz
    · obtain ⟨rfl, rfl⟩ := hx
      simp only [and_self, ite_true]
      constructor
      · rintro (hw | ⟨job, hm, h1, h2, hw⟩)
        · exact (empty_from hw).elim
        · rcases List.mem_cons.1 hm with rfl | hm
          · exact Or.inl hw
          · exact Or.inr ⟨job, hm, h1, h2, hw⟩
      · rintro (hw | ⟨job, hm, h1, h2, hw⟩)
        · exact Or.inr ⟨_, List.mem_cons_self, rfl, rfl, hw⟩
        · exact Or.inr ⟨job, List.mem_cons_of_mem _ hm, h1, h2, hw⟩
    · rw [ite_eq_right hx]
      constructor
      · rintro (hw | ⟨job, hm, h1, h2, hw⟩)
        · exact Or.inl hw
        · rcases List.mem_cons.1 hm with rfl | hm
          · exact absurd ⟨h1.symm, h2.symm⟩ hx
          · exact Or.inr ⟨job, hm, h1, h2, hw⟩
      · rintro (hw | ⟨job, hm, h1, h2, hw⟩)
        · exact Or.inl hw
        · exact Or.inr ⟨job, List.mem_cons_of_mem _ hm, h1, h2, hw⟩
  constructor
  · intro x z; obtain ⟨e1, e2, e3, _⟩ := same x z; rw [e1, e2, e3]; exact h.knows x z
  · intro x z i j; obtain ⟨e1, _, _, e4⟩ := same x z; rw [e1, e4]; exact h.visKnown x z i j
  · intro x z i j; rw [(same x z).2.2.2]; exact h.visSound x z i j
  · intro x z i j; rw [wait]; exact h.waitSound x z i j
  · intro x z i j x' z' i' j'; rw [(same x z).2.2.2, (same x' z').2.2.2, wait]; exact h.closed x z i j x' z' i' j'
  · intro x z i j; rw [(same x z).2.2.2, wait]; exact h.start x z i j
  · intro x z k hk h1
    rw [tile] at h1 ⊢; split
    · exact Or.inr (Or.inl rfl)
    · rename_i hx; rw [ite_eq_right hx] at h1; exact h.queuedOr x z k hk h1
  · intro x z
    rw [tile, queue]; split
    · rename_i hx; rw [hx.1, hx.2]; simp [hnd.1]
    · rename_i hx; rw [h.queued, hq, List.mem_cons, Prod.mk.injEq]; simp [hx]
  · rw [queue]; exact hnd.2
  · intro x z; rw [tile]; split
    · intro h1; cases h1
    · exact h.apart x z
  · intro x z
    rw [tile, jobs, List.map_cons, List.mem_cons, Prod.mk.injEq]; split
    · rename_i hx; simp [hx]
    · rename_i hx; rw [h.running]; simp [hx]
  · rw [jobs, List.map_cons, List.nodup_cons]
    refine ⟨fun h1 => ?_, h.jobsNodup⟩
    rw [(h.running tx tz).2 h1] at idle; cases idle
  · obtain ⟨l, h1, h2, h3⟩ := h.counted
    refine ⟨l, h1, by rw [count, h2], fun x z i j hi hj => ?_⟩
    rw [(same x z).2.2.2]; exact h3 x z i j hi hj

/-! ## A worker is done with a tile -/

theorem popcount_eq (r : Row) : popcount r = ((List.range 64).filter r.getLsbD).length := by
  unfold popcount; rw [List.countP_eq_length_filter]

/-- the cells of a tile that are in all rows of `r`, in the world -/
def cellsOf (tx tz : Int) (r : Nat → Row) : List (Int × Int) :=
  (List.range 64).flatMap fun j => ((List.range 64).filter (r j).getLsbD).map fun i => (cx tx i, cx tz j)

theorem foldl_add (g : Nat → Nat) : ∀ (l : List Nat) (n : Nat), l.foldl (fun n i => n + g i) n = n + (l.map g).sum
  | [], n => by simp
  | a :: l, n => by rw [List.foldl_cons, foldl_add g l]; simp [Nat.add_assoc]

theorem cellsOf_length (tx tz : Int) (r : Nat → Row) :
    (cellsOf tx tz r).length = (List.range 64).foldl (fun n i => n + popcount (r i)) 0 := by
  rw [foldl_add, Nat.zero_add]
  unfold cellsOf
  rw [List.length_flatMap]
  congr 1
  apply List.map_congr_left
  intro j _
  rw [List.length_map, popcount_eq]

theorem mem_cellsOf {tx tz : Int} {r : Nat → Row} {x z : Int} :
    (x, z) ∈ cellsOf tx tz r ↔ ∃ i j, i < 64 ∧ j < 64 ∧ (r j).getLsbD i = true ∧ x = cx tx i ∧ z = cx tz j := by
  unfold cellsOf
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter, Prod.mk.injEq]
  constructor
  · rintro ⟨j, hj, i, ⟨hi, h⟩, h1, h2⟩; exact ⟨i, j, hi, hj, h, h1.symm, h2.symm⟩
  · rintro ⟨i, j, hi, hj, h, h1, h2⟩; exact ⟨j, hj, i, ⟨hi, h⟩, h1.symm, h2.symm⟩

theorem cellsOf_nodup (tx tz : Int) (r : Nat → Row) : (cellsOf tx tz r).Nodup := by
  unfold cellsOf List.Nodup
  rw [List.pairwise_flatMap]
  constructor
  · intro j _
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (List.Pairwise.filter _ (List.nodup_range (n := 64)))
    intro a b ha hb hab h
    have ha := List.mem_range.1 (List.mem_filter.1 ha).1
    have hb := List.mem_range.1 (List.mem_filter.1 hb).1
    exact hab (cx_inj ha hb (Prod.mk.inj h).1).2
  · refine List.Pairwise.imp_of_mem ?_ (List.nodup_range (n := 64))
    intro a b ha hb hab x hx y hy h
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
    obtain ⟨i', _, rfl⟩ := List.mem_map.1 hy
    exact hab (cx_inj (List.mem_range.1 ha) (List.mem_range.1 hb) (Prod.mk.inj h).2).2

/-- the tile and the numbers when the new cells are in, before anything is handed over -/
def store (p : Patch) (j : Job) (jobs : List Job) (r : Filled) : Patch :=
  { p.put j.tx j.tz
      { p.tileAt j.tx j.tz with running := false, ready := true, known := r.known, count := r.count, pass := r.pass,
                                vis := Rows.make fun i => (p.tileAt j.tx j.tz).vis.row i ||| r.f.row i } with
    jobs := jobs, count := p.count + (List.range 64).foldl (fun n i => n + popcount (r.f.row i &&& r.count.row i)) 0 }

/-- the last thing in `fill_tile`: cells that came in while the tile was busy -/
def requeue (p : Patch) (tx tz : Int) : Patch :=
  let t := p.tileAt tx tz
  if (t.inn 0 ||| t.inn 1 ||| t.inn 2 ||| t.inn 3) ≠ 0 && !t.queued then p.enqueue tx tz else p

theorem finish_eq (p : Patch) (j : Job) (jobs : List Job) (r : Filled) (hc : (finish p j jobs r).capped = false) :
    p.capped = false ∧ finish p j jobs r = requeue ([0, 1, 2, 3].foldl (handOver j.tx j.tz r.f) (store p j jobs r)) j.tx j.tz := by
  have cap : ∀ (l : List Nat) (q : Patch), (l.foldl (handOver j.tx j.tz r.f) q).capped = q.capped := by
    intro l
    induction l with
    | nil => intro q; rfl
    | cons k l ih =>
      intro q
      obtain ⟨_, _, _, _, h, _⟩ := handOver_spec j.tx j.tz r.f q k
      rw [List.foldl_cons, ih, h]
  have capq : ∀ q : Patch, (requeue q j.tx j.tz).capped = q.capped := by
    intro q; unfold requeue; dsimp only; split <;> rfl
  have e : finish p j jobs r =
      let q := store p j jobs r
      let q := if q.count ≥ maxCells then { q with capped := true, queue := [] } else q
      if q.capped then q else requeue ([0, 1, 2, 3].foldl (handOver j.tx j.tz r.f) q) j.tx j.tz := rfl
  rw [e] at hc ⊢
  dsimp only at hc ⊢
  by_cases h1 : (store p j jobs r).count ≥ maxCells
  · rw [ite_eq_left h1] at hc
    simp at hc
  · rw [ite_eq_right h1] at hc ⊢
    cases h2 : (store p j jobs r).capped
    · exact ⟨h2, by simp⟩
    · rw [h2] at hc; simp [h2] at hc

theorem store_inv {cnt pas : Int → Int → Bool} {x0 z0 : Int} (hs : pas x0 z0 = true) {p : Patch} {a b : List Job} {j : Job}
    {r : Filled} (hj : p.jobs = a ++ j :: b)
    (hr : FilledOk (tileOf cnt j.tx j.tz) (tileOf pas j.tx j.tz) (p.tileAt j.tx j.tz).vis (fromRows j.inn j.seed) (p.tileAt j.tx j.tz).known r)
    (h : Inv cnt pas x0 z0 (fun _ _ _ _ => False) (fun _ _ => False) p) :
    Inv cnt pas x0 z0 (Handing j.tx j.tz r.f [0, 1, 2, 3]) (fun x z => x = j.tx ∧ z = j.tz) (store p j (a ++ b) r) := by
  have tile : ∀ x z, (store p j (a ++ b) r).tileAt x z = if x = j.tx ∧ z = j.tz then
      { p.tileAt j.tx j.tz with running := false, ready := true, known := r.known, count := r.count, pass := r.pass,
                                vis := Rows.make fun i => (p.tileAt j.tx j.tz).vis.row i ||| r.f.row i } else p.tileAt x z := by
    intro x z; exact tileAt_put p j.tx j.tz x z _
  have jobs : (store p j (a ++ b) r).jobs = a ++ b := rfl
  have queue : (store p j (a ++ b) r).queue = p.queue := rfl
  have count : (store p j (a ++ b) r).count = p.count + (cellsOf j.tx j.tz fun i => r.f.row i &&& r.count.row i).length := by
    rw [cellsOf_length]; rfl
  generalize store p j (a ++ b) r = q at *
  have hjm : j ∈ p.jobs := by rw [hj]; simp
  have away : (j.tx, j.tz) ∉ (a ++ b).map fun j => (j.tx, j.tz) := by
    have := h.jobsNodup
    rw [hj, List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at this
    intro hm
    rw [List.map_append, List.mem_append] at hm
    rcases hm with hm | hm
    · exact this.2.2 _ hm _ List.mem_cons_self rfl
    · exact this.2.1.1 hm
  have inn : ∀ x z, (q.tileAt x z).inn = (p.tileAt x z).inn := by
    intro x z; rw [tile]; split
    · rename_i hx; rw [hx.1, hx.2]
    · rfl
  have flag : ∀ x z, (q.tileAt x z).queued = (p.tileAt x z).queued := by
    intro x z; rw [tile]; split
    · rename_i hx; rw [hx.1, hx.2]
    · rfl
  have vis : ∀ x z i k, k < 64 → ((q.tileAt x z).vis.bit i k = true ↔
      (p.tileAt x z).vis.bit i k = true ∨ (x = j.tx ∧ z = j.tz ∧ r.f.bit i k = true)) := by
    intro x z i k hk
    rw [tile]; split
    · rename_i hx
      dsimp only
      rw [bit_make hk, BitVec.getLsbD_or, Bool.or_eq_true, hx.1, hx.2]
      simp [Rows.bit]
    · rename_i hx
      exact ⟨Or.inl, fun h1 => h1.elim id fun h2 => absurd ⟨h2.1, h2.2.1⟩ hx⟩
  have fromWaits : ∀ i k, (fromRows j.inn j.seed).bit i k = true → p.Waiting j.tx j.tz i k :=
    fun i k h1 => Or.inr ⟨j, hjm, rfl, rfl, h1⟩
  -- what the fill found is part of the patch
  have found : ∀ i k, r.f.bit i k = true → InPatch pas x0 z0 (cx j.tx i) (cx j.tz k) := by
    intro i k h1
    have hc := (hr.cells i k).1 h1
    clear h1
    induction hc with
    | base h2 h3 => exact h.waitSound _ _ _ _ h3.1 h3.2.1 (Or.inl (fromWaits _ _ h2)) h3.2.2.1
    | step _ h3 h4 ih => exact InPatch.step ih (beside_of_next (Or.inl ⟨rfl, rfl, h3⟩)) h4.2.2.1
  -- everything that was waiting and connects still waits or is reached now
  have after : ∀ x z i k, i < 64 → k < 64 → tileOf pas x z i k = true → p.Waiting x z i k →
      (q.tileAt x z).vis.bit i k = true ∨ q.Waiting x z i k := by
    intro x z i k hi hk hp hw
    rcases hw with hw | ⟨job, hm, h1, h2, hw⟩
    · right; left; rw [inn]; exact hw
    · rw [hj, List.mem_append, List.mem_cons] at hm
      by_cases hjj : job = j
      · subst hjj h1 h2
        left
        rw [vis _ _ _ _ hk]
        cases hv : (p.tileAt job.tx job.tz).vis.bit i k
        · exact Or.inr ⟨rfl, rfl, (hr.cells i k).2 (Conn.base hw ⟨hi, hk, hp, hv⟩)⟩
        · exact Or.inl rfl
      · right; right
        refine ⟨job, ?_, h1, h2, hw⟩
        rw [jobs, List.mem_append]
        rcases hm with hm | hm | hm
        · exact Or.inl hm
        · exact absurd hm hjj
        · exact Or.inr hm
  have before : ∀ x z i k, q.Waiting x z i k → p.Waiting x z i k := by
    intro x z i k hw
    rcases hw with hw | ⟨job, hm, h1, h2, hw⟩
    · left; rw [← inn]; exact hw
    · right
      refine ⟨job, ?_, h1, h2, hw⟩
      rw [jobs, List.mem_append] at hm
      rw [hj, List.mem_append, List.mem_cons]
      exact hm.elim Or.inl fun hm => Or.inr (Or.inr hm)
  constructor
  · intro x z
    rw [tile]; split
    · rename_i hx; rw [hx.1, hx.2]
      have : ∀ t : TileS, TileS.pass0 { t with running := false, ready := true, known := r.known, count := r.count, pass := r.pass, vis := Rows.make fun i => (p.tileAt j.tx j.tz).vis.row i ||| r.f.row i } = r.pass := fun _ => rfl
      rw [this]; exact hr.knows
    · exact h.knows x z
  · intro x z i k h1
    have hl := Rows.bit_lt h1
    rw [vis _ _ _ _ hl.2] at h1
    rw [tile]; split
    · rename_i hx
      rcases h1 with h1 | h1
      · rw [hx.1, hx.2] at h1; exact hr.more _ (h.visKnown _ _ _ _ h1)
      · exact hr.known _ _ h1.2.2
    · rename_i hx
      exact h.visKnown _ _ _ _ (h1.resolve_right fun h2 => hx ⟨h2.1, h2.2.1⟩)
  · intro x z i k h1
    have hl := Rows.bit_lt h1
    rw [vis _ _ _ _ hl.2] at h1
    rcases h1 with h1 | ⟨rfl, rfl, h1⟩
    · exact h.visSound _ _ _ _ h1
    · exact found _ _ h1
  · intro x z i k hi hk hw hp
    rcases hw with hw | ⟨m, hm, n, hn, rfl, rfl, h1, h2⟩
    · exact h.waitSound _ _ _ _ hi hk (Or.inl (before _ _ _ _ hw)) hp
    · have hm4 : m < 4 := by simp at hm; omega
      rw [along_spec _ hm4] at h2
      exact InPatch.step (found _ _ h2) (beside_of_next (Or.inr ⟨m, n, hm4, hn, rfl, rfl, rfl, h1⟩)) hp
  · intro x z i k x' z' i' k' h1 hn hi hk hp
    have hl := Rows.bit_lt h1
    rw [vis _ _ _ _ hl.2] at h1
    rcases h1 with h1 | ⟨rfl, rfl, h1⟩
    · rcases h.closed _ _ _ _ _ _ _ _ h1 hn hi hk hp with h2 | h2 | h2
      · left; rw [vis _ _ _ _ hk]; exact Or.inl h2
      · rcases after _ _ _ _ hi hk hp h2 with h3 | h3
        · exact Or.inl h3
        · exact Or.inr (Or.inl h3)
      · exact h2.elim
    · rcases hn with ⟨rfl, rfl, hn⟩ | ⟨m, n, hm, hn, rfl, rfl, h2, h3⟩
      · left; rw [vis _ _ _ _ hk]
        cases hv : (p.tileAt j.tx j.tz).vis.bit i' k'
        · exact Or.inr ⟨rfl, rfl, (hr.cells _ _).2 (((hr.cells _ _).1 h1).step hn ⟨hi, hk, hp, hv⟩)⟩
        · exact Or.inl rfl
      · right; right
        refine ⟨m, by simp; omega, n, hn, rfl, rfl, h3, ?_⟩
        rw [along_spec _ hm, ← h2]; exact h1
  · intro x z i k hi hk h1 h2
    rcases h.start x z i k hi hk h1 h2 with h3 | h3 | h3
    · left; rw [vis _ _ _ _ hk]; exact Or.inl h3
    · rcases after _ _ _ _ hi hk (by unfold tileOf; rw [h1, h2]; exact hs) h3 with h4 | h4
      · exact Or.inl h4
      · exact Or.inr (Or.inl h4)
    · exact h3.elim
  · intro x z k hk h1
    rw [inn] at h1
    rw [flag]
    rcases h.queuedOr x z k hk h1 with h2 | h2 | h2
    · exact Or.inl h2
    · by_cases hx : x = j.tx ∧ z = j.tz
      · exact Or.inr (Or.inr hx)
      · right; left; rw [tile, ite_eq_right hx]; exact h2
    · exact h2.elim
  · intro x z; rw [flag, queue]; exact h.queued x z
  · rw [queue]; exact h.queueNodup
  · intro x z h1
    rw [flag] at h1
    rw [tile]; split
    · rfl
    · exact h.apart x z h1
  · intro x z
    rw [jobs, tile]; split
    · rename_i hx; rw [hx.1, hx.2]; exact ⟨fun h1 => (by cases h1), fun h1 => absurd h1 away⟩
    · rename_i hx
      rw [h.running, hj]
      simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons, Prod.mk.injEq]
      exact ⟨fun h1 => h1.elim Or.inl fun h2 => h2.elim (fun h3 => absurd h3 hx) Or.inr, fun h1 => h1.elim Or.inl fun h2 => Or.inr (Or.inr h2)⟩
  · rw [jobs]
    have := h.jobsNodup
    rw [hj, List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at this
    rw [List.map_append, List.nodup_append]
    exact ⟨this.1, this.2.1.2, fun x hx y hy => this.2.2 x hx y (List.mem_cons_of_mem _ hy)⟩
  · obtain ⟨l, h1, h2, h3⟩ := h.counted
    refine ⟨l ++ cellsOf j.tx j.tz fun i => r.f.row i &&& r.count.row i, ?_, by rw [count, h2, List.length_append], ?_⟩
    · rw [List.nodup_append]
      refine ⟨h1, cellsOf_nodup _ _ _, ?_⟩
      rintro ⟨x, z⟩ hm _ hm' rfl
      obtain ⟨i, k, hi, hk, h4, rfl, rfl⟩ := mem_cellsOf.1 hm'
      rw [BitVec.getLsbD_and, Bool.and_eq_true] at h4
      have h5 := ((h3 _ _ _ _ hi hk).1 hm).1
      have h6 : Free (tileOf pas j.tx j.tz) (p.tileAt j.tx j.tz).vis i k := by
        have := (hr.cells i k).1 h4.1
        cases this with
        | base _ h7 => exact h7
        | step _ _ h7 => exact h7
      rw [h6.2.2.2] at h5; cases h5
    · intro x z i k hi hk
      rw [List.mem_append, h3 _ _ _ _ hi hk, mem_cellsOf, vis _ _ _ _ hk]
      constructor
      · rintro (h4 | ⟨i', k', hi', hk', h4, h5, h6⟩)
        · exact ⟨Or.inl h4.1, h4.2⟩
        · obtain ⟨rfl, rfl⟩ := cx_inj hi hi' h5
          obtain ⟨rfl, rfl⟩ := cx_inj hk hk' h6
          rw [BitVec.getLsbD_and, Bool.and_eq_true] at h4
          exact ⟨Or.inr ⟨rfl, rfl, h4.1⟩, by rw [← hr.knows.counts _ _ hi hk (hr.known _ _ h4.1)]; exact h4.2⟩
      · rintro ⟨h4 | ⟨rfl, rfl, h4⟩, h5⟩
        · exact Or.inl ⟨h4, h5⟩
        · refine Or.inr ⟨i, k, hi, hk, ?_, rfl, rfl⟩
          rw [BitVec.getLsbD_and, Bool.and_eq_true]
          exact ⟨h4, by rw [← hr.knows.counts _ _ hi hk (hr.known _ _ h4)] at h5; exact h5⟩

theorem requeue_inv {cnt pas : Int → Int → Bool} {x0 z0 : Int} {p : Patch} {tx tz : Int} {f : Rows}
    (hn : (tx, tz) ∉ p.jobs.map fun j => (j.tx, j.tz))
    (h : Inv cnt pas x0 z0 (Handing tx tz f []) (fun x z => x = tx ∧ z = tz) p) :
    Inv cnt pas x0 z0 (fun _ _ _ _ => False) (fun _ _ => False) (requeue p tx tz) := by
  have none : ∀ x z i j, ¬ Handing tx tz f [] x z i j := by rintro _ _ _ _ ⟨_, hm, _⟩; cases hm
  have hE : Inv cnt pas x0 z0 (fun _ _ _ _ => False) (fun x z => x = tx ∧ z = tz) p :=
    { h with
      waitSound := fun x z i j hi hj hw hp => h.waitSound x z i j hi hj (Or.inl (hw.resolve_right id)) hp
      closed := fun x z i j x' z' i' j' h1 h2 h3 h4 h5 => by
        rcases h.closed x z i j x' z' i' j' h1 h2 h3 h4 h5 with h6 | h6 | h6
        · exact Or.inl h6
        · exact Or.inr (Or.inl h6)
        · exact (none _ _ _ _ h6).elim
      start := fun x z i j h1 h2 h3 h4 => by
        rcases h.start x z i j h1 h2 h3 h4 with h6 | h6 | h6
        · exact Or.inl h6
        · exact Or.inr (Or.inl h6)
        · exact (none _ _ _ _ h6).elim }
  clear h none
  have idle : (p.tileAt tx tz).running = false := by
    cases h1 : (p.tileAt tx tz).running
    · rfl
    · exact absurd ((hE.running _ _).1 h1) hn
  unfold requeue
  dsimp only
  generalize hor : (p.tileAt tx tz).inn 0 ||| (p.tileAt tx tz).inn 1 ||| (p.tileAt tx tz).inn 2 ||| (p.tileAt tx tz).inn 3 = all
  by_cases h1 : (decide (all ≠ 0) && !(p.tileAt tx tz).queued) = true
  · rw [ite_eq_left h1]
    rw [Bool.and_eq_true, Bool.not_eq_true'] at h1
    have tile : ∀ x z, (p.enqueue tx tz).tileAt x z = if x = tx ∧ z = tz then { p.tileAt tx tz with queued := true } else p.tileAt x z :=
      fun x z => tileAt_put p tx tz x z _
    have queue : (p.enqueue tx tz).queue = p.queue ++ [(tx, tz)] := rfl
    have jobs : (p.enqueue tx tz).jobs = p.jobs := rfl
    have count : (p.enqueue tx tz).count = p.count := rfl
    generalize p.enqueue tx tz = q at *
    have same : ∀ x z, (q.tileAt x z).known = (p.tileAt x z).known ∧ (q.tileAt x z).count = (p.tileAt x z).count ∧
        (q.tileAt x z).pass0 = (p.tileAt x z).pass0 ∧ (q.tileAt x z).vis = (p.tileAt x z).vis ∧
        (q.tileAt x z).running = (p.tileAt x z).running ∧ (q.tileAt x z).inn = (p.tileAt x z).inn := by
      intro x z; rw [tile]; split
      · rename_i hx; rw [hx.1, hx.2]; simp [TileS.pass0]
      · simp
    have wait : ∀ x z i j, q.Waiting x z i j ↔ p.Waiting x z i j := by
      intro x z i j; unfold Patch.Waiting; rw [(same x z).2.2.2.2.2, jobs]
    constructor
    · intro x z; obtain ⟨e1, e2, e3, _⟩ := same x z; rw [e1, e2, e3]; exact hE.knows x z
    · intro x z i j; obtain ⟨e1, _, _, e4, _⟩ := same x z; rw [e1, e4]; exact hE.visKnown x z i j
    · intro x z i j; rw [(same x z).2.2.2.1]; exact hE.visSound x z i j
    · intro x z i j; rw [wait]; exact hE.waitSound x z i j
    · intro x z i j x' z' i' j'; rw [(same x z).2.2.2.1, (same x' z').2.2.2.1, wait]; exact hE.closed x z i j x' z' i' j'
    · intro x z i j; rw [(same x z).2.2.2.1, wait]; exact hE.start x z i j
    · intro x z k hk h2
      rw [(same x z).2.2.2.2.2] at h2
      rw [(same x z).2.2.2.2.1, tile]
      split
      · exact Or.inl rfl
      · rename_i hx
        rcases hE.queuedOr x z k hk h2 with h3 | h3 | h3
        · exact Or.inl h3
        · exact Or.inr (Or.inl h3)
        · exact absurd h3 hx
    · intro x z
      rw [tile, queue, List.mem_append, List.mem_singleton, Prod.mk.injEq]
      split
      · rename_i hx; simp [hx]
      · rename_i hx; rw [hE.queued]; simp [hx]
    · rw [queue, List.nodup_append]
      refine ⟨hE.queueNodup, by simp, fun a ha b hb hab => ?_⟩
      rw [List.mem_singleton] at hb
      rw [hab, hb] at ha
      rw [(hE.queued _ _).2 ha] at h1
      cases h1.2
    · intro x z
      rw [(same x z).2.2.2.2.1, tile]
      split
      · rename_i hx; rw [hx.1, hx.2]; exact fun _ => idle
      · exact hE.apart x z
    · intro x z; rw [(same x z).2.2.2.2.1, jobs]; exact hE.running x z
    · rw [jobs]; exact hE.jobsNodup
    · obtain ⟨l, h2, h3, h4⟩ := hE.counted
      refine ⟨l, h2, by rw [count, h3], fun x z i j hi hj => ?_⟩
      rw [(same x z).2.2.2.1]; exact h4 x z i j hi hj
  · rw [ite_eq_right h1]
    refine { hE with queuedOr := fun x z k hk h2 => ?_ }
    rcases hE.queuedOr x z k hk h2 with h3 | h3 | ⟨rfl, rfl⟩
    · exact Or.inl h3
    · exact Or.inr (Or.inl h3)
    · left
      cases h4 : (p.tileAt x z).queued
      · exfalso
        apply h1
        rw [h4]
        simp only [Bool.not_false, Bool.and_true, decide_eq_true_eq]
        intro h5
        apply h2
        rw [h5] at hor
        apply BitVec.eq_of_getLsbD_eq
        intro n hn
        have h6 := congrArg (fun r : Row => r.getLsbD n) hor
        simp only [BitVec.getLsbD_or, no_bit, Bool.or_eq_false_iff] at h6
        rw [no_bit]
        have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl
        · exact h6.1.1.1
        · exact h6.1.1.2
        · exact h6.1.2
        · exact h6.2
      · rfl

/-- a tile only goes into the queue when cells are handed over to it -/
theorem handOver_queue (tx tz : Int) (f : Rows) (p : Patch) (k : Nat) :
    ∀ t ∈ (handOver tx tz f p k).queue, t ∈ p.queue ∨ (along f k ≠ 0 ∧ t = (tx + DX k, tz + DZ k)) := by
  intro t ht
  by_cases h0 : along f k = 0
  · unfold handOver at ht; dsimp only at ht; rw [ite_eq_left h0] at ht; exact Or.inl ht
  · obtain ⟨_, enq, _, _, _, h, _⟩ := handOver_spec tx tz f p k
    rw [h] at ht
    split at ht
    · rcases List.mem_append.1 ht with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h0, by simpa using h⟩
    · exact Or.inl ht

/-- and then it is beside the patch -/
theorem touched_side {pas : Int → Int → Bool} {x0 z0 tx tz : Int} {f : Rows} {k : Nat} (hk : k < 4) (hf : ∀ i j, f.bit i j = true → InPatch pas x0 z0 (cx tx i) (cx tz j))
    (h : along f k ≠ 0) : Touched pas x0 z0 (tx + DX k) (tz + DZ k) := by
  have : ∃ n, (along f k).getLsbD n = true := by
    refine Classical.byContradiction fun hn => h (BitVec.eq_of_getLsbD_eq fun n _ => ?_)
    rw [no_bit]; exact Bool.eq_false_iff.2 fun h => hn ⟨n, h⟩
  obtain ⟨n, hn⟩ := this
  have hlt : n < 64 := BitVec.lt_of_getLsbD hn
  rw [along_spec f hk] at hn
  have nx : Next tx tz (side k n).1 (side k n).2 (tx + DX k) (tz + DZ k) (side (k ^^^ 1) n).1 (side (k ^^^ 1) n).2 := Or.inr ⟨k, n, hk, hlt, rfl, rfl, rfl, rfl⟩
  have lt := side_lt (k := k ^^^ 1) hlt
  exact Or.inr ⟨_, _, _, _, hf _ _ hn, beside_of_next nx, by unfold cx; omega, by unfold cx; omega⟩

/-- the invariant holds after every step, as long as the measurement isn't cut off at `MAX_CELLS`. Only tiles that are touched are ever worked on -/
theorem runs_inv {cnt pas : Int → Int → Bool} {x0 z0 : Int} (hs : pas x0 z0 = true) {asker : Int → Int → Asker}
    (ok : ∀ tx tz, Touched pas x0 z0 tx tz → Nonempty ((asker tx tz).Ok (tileOf cnt tx tz) (tileOf pas tx tz))) {p : Patch} (h : Runs asker x0 z0 p) :
    p.capped = false → Inv cnt pas x0 z0 (fun _ _ _ _ => False) (fun _ _ => False) p ∧ (∀ t ∈ p.queue, Touched pas x0 z0 t.1 t.2) ∧ ∀ j ∈ p.jobs, Touched pas x0 z0 j.tx j.tz := by
  induction h with
  | start =>
    intro _
    exact ⟨start_inv hs, (fun _ h => nomatch h), fun j hj => by
      have : j = ⟨x0 / 64, z0 / 64, fun _ => 0, some ((x0 % 64).toNat, (z0 % 64).toNat)⟩ := by simpa [startPatch] using hj
      subst this; exact Or.inl ⟨rfl, rfl⟩⟩
  | step _ h1 ih =>
    cases h1 with
    | take tx tz q hq =>
      intro hc
      obtain ⟨i1, i2, i3⟩ := ih hc
      rw [hq] at i2
      refine ⟨take_inv hq i1, fun t ht => i2 t (List.mem_cons_of_mem _ ht), fun j hj => ?_⟩
      rcases List.mem_cons.1 hj with rfl | hj
      · exact i2 (tx, tz) List.mem_cons_self
      · exact i3 j hj
    | finish a b j r hj hf =>
      intro hc
      rename_i p' _
      obtain ⟨hc', he⟩ := finish_eq p' j (a ++ b) r hc
      obtain ⟨hi, hq, ht⟩ := ih hc'
      rw [he]
      have hjt := ht j (by rw [hj]; simp)
      obtain ⟨o⟩ := ok j.tx j.tz hjt
      have hfill := fillLoop_spec o _ _ _ _ _ _ hf (hi.knows j.tx j.tz) (fun i k h1 => by rw [zero_bit] at h1; cases h1)
        (fun k h1 => by rw [Option.getD_none, o.start] at h1; cases h1)
      have h0 := store_inv hs hj hfill hi
      have h1 := handOver_inv hs (by omega) h0
      have h2 := handOver_inv hs (by omega) h1
      have h3 := handOver_inv hs (by omega) h2
      have h4 := handOver_inv hs (by omega) h3
      have marked : ∀ i k, r.f.bit i k = true → InPatch pas x0 z0 (cx j.tx i) (cx j.tz k) := by
        intro i k hb
        refine h0.visSound j.tx j.tz i k ?_
        have : (store p' j (a ++ b) r).tileAt j.tx j.tz = _ := tileAt_put p' j.tx j.tz j.tx j.tz _
        rw [this, ite_eq_left ⟨rfl, rfl⟩]
        have lt := Rows.bit_lt hb
        show (Rows.make fun i => (p'.tileAt j.tx j.tz).vis.row i ||| r.f.row i).bit i k = true
        rw [bit_make lt.2, BitVec.getLsbD_or]
        unfold Rows.bit at hb; rw [hb, Bool.or_true]
      have qs : ∀ (l : List Nat) (q : Patch), (∀ k ∈ l, k < 4) → (∀ t ∈ q.queue, Touched pas x0 z0 t.1 t.2) → ∀ t ∈ (l.foldl (handOver j.tx j.tz r.f) q).queue, Touched pas x0 z0 t.1 t.2 := by
        intro l
        induction l with
        | nil => intro q _ h; exact h
        | cons k l ih =>
          intro q hl h
          rw [List.foldl_cons]
          refine ih _ (fun k hk => hl k (List.mem_cons_of_mem _ hk)) fun t ht => ?_
          rcases handOver_queue j.tx j.tz r.f q k t ht with h1 | ⟨h1, rfl⟩
          · exact h t h1
          · exact touched_side (hl k List.mem_cons_self) marked h1
      have qs := qs [0, 1, 2, 3] (store p' j (a ++ b) r) (by decide) hq
      have jobs : ∀ (l : List Nat) (q : Patch), (l.foldl (handOver j.tx j.tz r.f) q).jobs = q.jobs := by
        intro l
        induction l with
        | nil => intro q; rfl
        | cons k l ih =>
          intro q
          obtain ⟨_, _, h, _⟩ := handOver_spec j.tx j.tz r.f q k
          rw [List.foldl_cons, ih, h]
      have jobs := jobs [0, 1, 2, 3] (store p' j (a ++ b) r)
      refine ⟨requeue_inv ?_ h4, ?_, ?_⟩
      rotate_left
      · intro t ht
        unfold requeue at ht; dsimp only at ht
        split at ht
        · rcases List.mem_append.1 ht with h | h
          · exact qs t h
          · have : t = (j.tx, j.tz) := by simpa using h
            subst this; exact hjt
        · exact qs t ht
      · intro k hk
        have : (requeue ([0, 1, 2, 3].foldl (handOver j.tx j.tz r.f) (store p' j (a ++ b) r)) j.tx j.tz).jobs = a ++ b := by
          unfold requeue; dsimp only; split <;> exact jobs
        rw [this] at hk
        exact ht k (by rw [hj]; rcases List.mem_append.1 hk with h | h <;> simp [h])
      rw [jobs]
      show (j.tx, j.tz) ∉ (a ++ b).map fun j => (j.tx, j.tz)
      have hnd := hi.jobsNodup
      rw [hj, List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at hnd
      intro hm
      rw [List.map_append, List.mem_append] at hm
      rcases hm with hm | hm
      · exact hnd.2.2 _ hm _ List.mem_cons_self rfl
      · exact hnd.2.1.1 hm

/-- **The flood fill counts the right cells.** `pas` are the cells that connect (the biome and the rivers it bridges) and
`cnt` those that count (the biome). If `tile_start` and `tile_blocks` give the right cells for every tile that the fill can come to, then whatever
order the workers do their steps in: when the measurement is done and was not cut off at `MAX_CELLS`, its count is the
number of cells that count and can be reached from the start through cells that connect. That number is given by a list
of all of these cells without any of them twice. -/
theorem count_correct {cnt pas : Int → Int → Bool} {x0 z0 : Int} (hs : pas x0 z0 = true) {asker : Int → Int → Asker}
    (ok : ∀ tx tz, Touched pas x0 z0 tx tz → Nonempty ((asker tx tz).Ok (tileOf cnt tx tz) (tileOf pas tx tz))) {p : Patch} (h : Runs asker x0 z0 p)
    (hd : p.done) (hc : p.capped = false) :
    ∃ l : List (Int × Int), l.Nodup ∧ (∀ x z, (x, z) ∈ l ↔ InPatch pas x0 z0 x z ∧ cnt x z = true) ∧ p.count = l.length := by
  have hi := (runs_inv hs ok h hc).1
  have idle : ∀ x z i j, ¬ p.Waiting x z i j := by
    rintro x z i j (hw | ⟨_, hm, _⟩)
    · have hl := Rows.bit_lt hw
      rcases (fromRows_spec _ _ hl.1 hl.2).1 hw with ⟨k, n, hk, h1, _⟩ | h1
      · have h2 : (p.tileAt x z).inn k ≠ 0 := by intro h0; rw [h0] at h1; simp at h1
        rcases hi.queuedOr x z k hk h2 with h3 | h3 | h3
        · have := (hi.queued x z).1 h3; rw [hd.2] at this; cases this
        · have := (hi.running x z).1 h3; rw [hd.1] at this; cases this
        · exact h3
      · cases h1
    · rw [hd.1] at hm; cases hm
  have place : ∀ x : Int, x = cx (x / 64) (x % 64).toNat ∧ (x % 64).toNat < 64 := by intro x; unfold cx; omega
  have all : ∀ x z, InPatch pas x0 z0 x z → ∀ tx tz i j, i < 64 → j < 64 → x = cx tx i → z = cx tz j → (p.tileAt tx tz).vis.bit i j = true := by
    intro x z hp
    induction hp with
    | start _ =>
      intro tx tz i j h1 h2 h3 h4
      rcases hi.start tx tz i j h1 h2 h3.symm h4.symm with h5 | h5 | h5
      · exact h5
      · exact (idle _ _ _ _ h5).elim
      · exact h5.elim
    | @step x z x' z' _ hb hp ih =>
      intro tx tz i j h1 h2 h3 h4
      have hx := place x
      have hz := place z
      have hv := ih _ _ _ _ hx.2 hz.2 hx.1 hz.1
      rw [hx.1, hz.1] at hb
      obtain ⟨tx', tz', i', j', hi', hj', e1, e2, hn⟩ := next_of_beside hx.2 hz.2 hb
      obtain ⟨rfl, rfl⟩ := cx_inj h1 hi' (h3.symm.trans e1)
      obtain ⟨rfl, rfl⟩ := cx_inj h2 hj' (h4.symm.trans e2)
      rcases hi.closed _ _ _ _ _ _ _ _ hv hn hi' hj' (by unfold tileOf; rw [← e1, ← e2]; exact hp) with h5 | h5 | h5
      · exact h5
      · exact (idle _ _ _ _ h5).elim
      · exact h5.elim
  obtain ⟨l, h1, h2, h3⟩ := hi.counted
  refine ⟨l, h1, fun x z => ?_, h2⟩
  have hx := place x
  have hz := place z
  have h4 := h3 (x / 64) (z / 64) (x % 64).toNat (z % 64).toNat hx.2 hz.2
  unfold tileOf at h4
  rw [← hx.1, ← hz.1] at h4
  rw [h4]
  constructor
  · rintro ⟨h5, h6⟩
    refine ⟨?_, h6⟩
    have := hi.visSound _ _ _ _ h5
    rw [← hx.1, ← hz.1] at this
    exact this
  · rintro ⟨h5, h6⟩
    exact ⟨all x z h5 _ _ _ _ hx.2 hz.2 hx.1 hz.1, h6⟩

end MeasureProof
