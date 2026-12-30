import MeasureProof.Plan

/-! # The surface biome of blocks and cells

This follows `band`, `block_states`, `settle`, `find_bands` and `cell_states` in tile.c, for one block and for one vector of
cells at a time. The lists in C only keep the vectors that still have an unknown cell, and no vector has an influence on
another one. A vector is an array here, with `n` lanes (`VL`, 4 or 8).

How the ranges are calculated isn't in here. `Views` has all that the code compares with something, and `Views.Sound` says
that the value from cubiomes is in every one of them. That is what check.c tests.

A cell that is `NONE` in the end is one that cubiomes is asked for, so that is always right, only slow. -/

namespace MeasureProof

/-- a cell of the tile, its column and its row -/
abbrev Cell := Nat × Nat

def Cell.InTile (c : Cell) : Prop := c.1 < 64 ∧ c.2 < 64

/-- the block of a cell -/
def Cell.block (c : Cell) : Nat := c.2 / 8 * 8 + c.1 / 8

/-- the ranges that are made in a tile -/
structure Views where
  /-- `s->range[a][b]`, for a block. (In `begin` a value without polynomials has -FAR..FAR instead) -/
  block : Nat → Nat → Span
  /-- the polynomials with all coarse octaves, `poly(s, a + ALL, i)` with its `err` on both sides -/
  rough : Nat → Cell → Span
  /-- the polynomials of the coarsest octaves and the others calculated, with that `err` -/
  coarse : Nat → Cell → Span
  /-- is there something else than coarse octaves: `fit[a].coarse < noct[a]` -/
  fine : Nat → Bool
  /-- all octaves in single precision, `s->val[a][i]`, and the same with `near` on both sides -/
  value : Nat → Cell → Rat
  all : Nat → Cell → Span
  /-- the ranges of continentalness in `cell_states` before it has all octaves, in their order: the polynomials, the same
  with one more pair of octaves every time, and the polynomials of the coarsest octaves with the others -/
  steps : List (Cell → Span)
  /-- the ranges in `cell_depths` for each stage, which also depend on what was calculated before -/
  stage : Nat → Nat → Cell → Span
  /-- `find_depth` for a block in `begin`, and for a cell in one of the stages of `cell_depths`. It gets the ranges of the
  climate values. The result also depends on the other blocks or cells in the vector, by which it limits its loops -/
  blockDepth : Nat → (Nat → Span) → Span
  stageDepth : Nat → Cell → (Nat → Span) → Span

/-- Every range has the value from cubiomes in it: `v a c` is the climate value `a` of cell `c` times 10000, before it is
rounded towards 0 (`exact_value`), and `d c` is its depth -/
structure Views.Sound (r : Views) (v : Nat → Cell → Rat) (d : Cell → Int) : Prop where
  block : ∀ a < 5, ∀ c : Cell, c.InTile → (r.block a c.block).has (v a c)
  rough : ∀ a < 5, ∀ c : Cell, c.InTile → (r.rough a c).has (v a c)
  coarse : ∀ a < 5, ∀ c : Cell, c.InTile → (r.coarse a c).has (v a c)
  all : ∀ a < 5, ∀ c : Cell, c.InTile → (r.all a c).has (v a c) ∧ (r.all a c).has (r.value a c)
  steps : ∀ s ∈ r.steps, ∀ c : Cell, c.InTile → (s c).has (v C c)
  stage : ∀ m < 4, ∀ a < 5, ∀ c : Cell, c.InTile → (r.stage m a c).has (v a c)
  blockDepth : ∀ x, ∀ c : Cell, c.InTile → (∀ a < 5, (x a).has (v a c)) → (r.blockDepth c.block x).hasInt (d c)
  stageDepth : ∀ m < 4, ∀ x, ∀ c : Cell, c.InTile → (∀ a < 5, (x a).has (v a c)) → (r.stageDepth m c x).hasInt (d c)

/-- the vector with these lanes, and a lane of a vector -/
def lanes {α : Type} (n : Nat) (f : Nat → α) : Array α := (Array.range n).map f
def lane {α : Type} [Inhabited α] (x : Array α) (k : Nat) : α := x.getD k default

theorem lane_lanes {α : Type} [Inhabited α] {n k : Nat} (hk : k < n) (f : Nat → α) : lane (lanes n f) k = f k := by
  unfold lane lanes; simp [Array.getD, hk]

/-- `any`, for a vector with `n` lanes -/
def anyLane (n : Nat) (m : Nat → Bool) : Bool := (List.range n).any m

/-- `band` -/
def band (x : Rat) (e : List Rat) (lo hi : Nat) : Nat := lo + (List.range' lo (hi - lo)).countP fun k => decide (e.getD k 0 ≤ x)

/-- `s->lo[a][b]` and `s->hi[a][b]` from `block_bands` -/
def blockLo (p : Plan) (r : Views) (a b : Nat) : Nat := band (r.block a b).lo (p.e a) 0 (p.ne a)
def blockHi (p : Plan) (r : Views) (a b : Nat) : Nat := band (r.block a b).hi (p.e a) 0 (p.ne a)

/-- the numbers from `l` to `h` -/
def upTo (l h : Nat) : List Nat := List.range' l (h + 1 - l)

/-! ## Whole blocks -/

/-- `to`, `one` and `mixed` in `block_states` -/
structure Seen where
  to : List (List Nat)
  one : Option Nat
  mixed : Bool

/-- one more combination that a block can have -/
def Seen.next (p : Plan) (x : Seen) (q : List Nat) : Seen :=
  if p.known q = NONE then (if x.to.length < 24 then { x with to := x.to ++ [q] } else { x with mixed := true })
  else match x.one with
    | none => { x with one := some (p.known q) }
    | some o => { x with mixed := x.mixed || o != p.known q }

/-- one more climate value for block `b`. The second part says that it is done -/
def blockAxis (p : Plan) (r : Views) (b : Nat) (x : Seen × Bool) (a : Nat) : Seen × Bool :=
  if x.2 || x.1.mixed then x
  else
    let y := (x.1.to.flatMap fun q => (upTo (blockLo p r a b) (blockHi p r a b)).map fun j => q ++ [j]).foldl (Seen.next p) ⟨[], x.1.one, false⟩
    (y, !y.mixed && y.to.isEmpty)

/-- one more state that a block can have by its continentalness: `one` and `mixed` -/
def blockLast (x : Option Nat × Bool) (c : Nat) : Option Nat × Bool := (some (x.1.getD c), x.2 || x.1.getD c != c)

/-- `block_states` for block `b`: what all of its cells are, or `none` if they can be different things -/
def blockState (p : Plan) (r : Views) (b : Nat) : Option Nat :=
  let x := p.ax.foldl (blockAxis p r b) (⟨[[]], none, false⟩, false)
  if x.2 then x.1.one
  else if p.ne C = 0 then none
  else
    let y := (x.1.to.flatMap fun q => (upTo (blockLo p r C b) (blockHi p r C b)).map fun j => p.row q j).foldl blockLast (x.1.one, x.1.mixed)
    if y.2 then none else y.1

/-! ## Vectors of cells -/

/-- `find_bands` for a vector with the cells `c`: the bands that are added to `idx`. `l` and `h` are those of the block.
`v` is what `ask_cubiomes` gives -/
def findBands (n : Nat) (p : Plan) (r : Views) (v : Nat → Cell → Rat) (c : Nat → Cell) (a l h : Nat) (state : Array Nat) : Nat → Nat :=
  let differ := fun (s : Cell → Span) k => band (s (c k)).lo (p.e a) l h != band (s (c k)).hi (p.e a) l h && lane state k == NONE
  if l < h then
    if anyLane n (differ (r.rough a)) then
      if r.fine a && !anyLane n (differ (r.coarse a)) then fun k => band (r.coarse a (c k)).lo (p.e a) l h
      else fun k => band (if differ (r.all a) k then v a (c k) else r.value a (c k)) (p.e a) l h
    else fun k => band (r.rough a (c k)).lo (p.e a) l h
  else fun _ => l

/-- one edge in the loop of `settle` where all lanes have the same row: `c`, `st` and `ask` for one lane -/
def settleEdge (p : Plan) (q : List Nat) (x : Span) (y : Nat × Nat × Bool) (k : Nat) : Nat × Nat × Bool :=
  let d := p.row q (k + 1)
  let e := (p.e C).getD k 0
  if d = y.1 then y else (d, if e ≤ x.lo then d else y.2.1, y.2.2 && (decide (e ≤ x.lo) == decide (e ≤ x.hi)))

/-- `settle`: the new states of a vector if continentalness is in the ranges `x` -/
def settle (n : Nat) (p : Plan) (idx : Array (List Nat)) (x : Nat → Span) (state : Array Nat) : Array Nat :=
  match (List.range n).find? (lane state · == NONE) with
  | none => state
  | some f =>
    if (List.range n).all fun k => lane state k != NONE || lane idx k == lane idx f then lanes n fun k =>
      let y := (List.range (p.ne C)).foldl (settleEdge p (lane idx f) (x k)) (p.row (lane idx f) 0, p.row (lane idx f) 0, lane state k == NONE)
      if y.2.2 then y.2.1 else lane state k
    else lanes n fun k =>
      if lane state k = NONE then
        let frm := band (x k).lo (p.e C) 0 (p.ne C)
        let to := band (x k).hi (p.e C) 0 (p.ne C)
        let c := p.row (lane idx k) frm
        if (upTo frm to).all fun l => p.row (lane idx k) l == c then c else lane state k
      else lane state k

/-- one round in `cell_states`, for the climate value `a`: `idx` and `state` -/
def cellRound (n : Nat) (p : Plan) (r : Views) (v : Nat → Cell → Rat) (b : Nat) (c : Nat → Cell) (x : Array (List Nat) × Array Nat) (a : Nat) :
    Array (List Nat) × Array Nat :=
  if anyLane n (lane x.2 · == NONE) then
    let idx := lanes n fun k => lane x.1 k ++ [findBands n p r v c a (blockLo p r a b) (blockHi p r a b) x.2 k]
    (idx, lanes n fun k => p.known (lane idx k))
  else x

/-- `cell_states` for a vector with the cells `c`, that are in block `b` -/
def cellStates (n : Nat) (p : Plan) (r : Views) (v : Nat → Cell → Rat) (b : Nat) (c : Nat → Cell) : Array Nat :=
  let x := if p.ax.all fun a => blockLo p r a b == blockHi p r a b then (lanes n fun _ => p.ax.map (blockLo p r · b), lanes n fun _ => NONE)
    else p.ax.foldl (cellRound n p r v b c) (lanes n fun _ => [], lanes n fun _ => NONE)
  if p.ne C = 0 then x.2
  else
    let s := r.steps.foldl (fun s y => settle n p x.1 (fun k => y (c k)) s) x.2
    let s := settle n p x.1 (fun k => r.all C (c k)) s
    settle n p x.1 (fun k => let w := if lane s k = NONE then v C (c k) else r.value C (c k); ⟨w, w⟩) s

/-! ## Bands -/

theorem band_mono {x y : Rat} (h : x ≤ y) (e : List Rat) (l m : Nat) : band x e l m ≤ band y e l m := by
  unfold band
  refine Nat.add_le_add_left (List.countP_mono_left fun k _ hk => ?_) _
  rw [decide_eq_true_eq] at hk ⊢; exact Rat.le_trans hk h

theorem band_ge (x : Rat) (e : List Rat) (l m : Nat) : l ≤ band x e l m := Nat.le_add_right _ _

theorem band_le (x : Rat) (e : List Rat) {l m : Nat} (h : l ≤ m) : band x e l m ≤ m := by
  unfold band
  have := List.countP_le_length (p := fun k => decide (e.getD k 0 ≤ x)) (l := List.range' l (m - l))
  rw [List.length_range'] at this
  omega

/-- the number of edges that are not over `x` -/
def reached (e : List Rat) (x : Rat) : Nat := e.countP fun y => decide (y ≤ x)

theorem band_all (x : Rat) (e : List Rat) : band x e 0 e.length = reached e x := by
  unfold band reached
  rw [Nat.zero_add, Nat.sub_zero, ← List.range_eq_range']
  have : e = (List.range e.length).map fun k => e.getD k 0 := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2; simp [h1]
  conv => rhs; rw [this]
  rw [List.countP_map]; rfl

/-- when it is known to be from `l` to `m`, these edges are enough -/
theorem band_part {x : Rat} {e : List Rat} (hs : e.Pairwise fun a b => b ≤ x → a ≤ x) {l m : Nat} (h1 : l ≤ reached e x) (h2 : reached e x ≤ m)
    (hm : m ≤ e.length) : band x e l m = reached e x := by
  have hc := count_first (p := fun y : Rat => decide (y ≤ x)) (l := e) (hs.imp fun {a b} h => by simpa using h)
  have key : ∀ d, l + d ≤ e.length → (List.range' l d).countP (fun k => decide (e.getD k 0 ≤ x)) = min d (reached e x - l) := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      rw [List.range'_concat, List.countP_append, ih (by omega), List.countP_singleton]
      rw [Nat.one_mul]
      have hk : l + d < e.length := by omega
      have := hc (l + d) hk
      rw [show e.getD (l + d) 0 = e[l + d] by simp [hk]]
      unfold reached at *
      split
      · rename_i h; have := this.1 h; omega
      · rename_i h; have := mt this.2 h; omega
  unfold band
  rw [key (m - l) (by omega)]
  omega

theorem mem_upTo {l h j : Nat} : j ∈ upTo l h ↔ l ≤ j ∧ j ≤ h := by
  unfold upTo; rw [List.mem_range'_1]; omega

/-! ## One cell

From here on `w a` are the climate values of a cell, and `s` is what it is on the surface. -/

/-- the values of one cell are in the ranges of its block -/
def InBlock (r : Views) (b : Nat) (w : Nat → Rat) : Prop := ∀ a < 5, (r.block a b).has (w a)

variable {F : Floats} {p : Plan} {S : (Nat → Rat) → Nat} {r : Views}

theorem reached_eq (p : Plan) (w : Nat → Rat) (a : Nat) : reached (p.e a) (w a) = p.bandAt w a := rfl

theorem block_bands_spec (p : Plan) {b : Nat} {w : Nat → Rat} (hb : InBlock r b w) {a : Nat} (ha : a < 5) :
    blockLo p r a b ≤ p.bandAt w a ∧ p.bandAt w a ≤ blockHi p r a b ∧ blockHi p r a b ≤ p.ne a := by
  obtain ⟨h1, h2⟩ := hb a ha
  unfold blockLo blockHi
  rw [← reached_eq, ← band_all]
  exact ⟨band_mono h1 _ _ _, band_mono h2 _ _ _, band_le _ _ (Nat.zero_le _)⟩

/-- the bands of a cell are one of the ways to go on -/
theorem bands_mem_exts (p : Plan) (w : Nat → Rat) : ∀ l : List Nat, l.map (p.bandAt w) ∈ exts p.ne l
  | [] => by simp [exts]
  | a :: l => mem_exts.2 ⟨List.countP_le_length, bands_mem_exts p w l⟩

theorem known_right (hp : PlanOk F p S) {w : Nat → Rat} (hw : ∀ a < 5, F.is (w a)) {d l : List Nat} (hd : p.ax = d ++ l)
    (hk : p.known (d.map (p.bandAt w)) ≠ NONE) : p.known (d.map (p.bandAt w)) = S w := by
  have := hp.known _ hk (l.map (p.bandAt w)) (by rw [List.length_map, hd, List.drop_left]; exact bands_mem_exts p w l) (p.bandAt w C) List.countP_le_length
  rw [← this, ← hp.row w hw, hd, List.map_append]

/-! ### Blocks -/

/-- the cell is accounted for -/
def Seen.Has (x : Seen) (q : List Nat) (s : Nat) : Prop := x.mixed = true ∨ x.one = some s ∨ q ∈ x.to

theorem Seen.next_has {x : Seen} {q : List Nat} {s : Nat} (h : x.Has q s) (q' : List Nat) : (x.next p q').Has q s := by
  unfold Seen.next Seen.Has at *
  split
  · split
    · rcases h with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (List.mem_append_left _ h))
    · exact Or.inl rfl
  · split
    · rename_i h1; rw [h1] at h
      rcases h with h | h | h
      · exact Or.inl h
      · cases h
      · exact Or.inr (Or.inr h)
    · rename_i h1; rw [h1] at h
      rcases h with h | h | h
      · left; dsimp only; rw [h]; rfl
      · right; left; dsimp only; rw [h1]; exact h
      · exact Or.inr (Or.inr h)

theorem Seen.next_new {x : Seen} {q : List Nat} {s : Nat} (h : p.known q ≠ NONE → p.known q = s) : (x.next p q).Has q s := by
  unfold Seen.next Seen.Has
  split
  · split
    · exact Or.inr (Or.inr (by simp))
    · exact Or.inl rfl
  · rename_i h0
    have h := h h0
    split
    · right; left; dsimp only; rw [h]
    · rename_i o h1
      by_cases e : o = s
      · right; left; dsimp only; rw [h1, e]
      · left; dsimp only; rw [h]; simp [e]

theorem Seen.fold_has {q : List Nat} {s : Nat} : ∀ (l : List (List Nat)) (x : Seen), x.Has q s → (l.foldl (Seen.next p) x).Has q s
  | [], _, h => h
  | q' :: l, _, h => Seen.fold_has l _ (Seen.next_has h q')

theorem Seen.fold_new {q : List Nat} {s : Nat} (h : p.known q ≠ NONE → p.known q = s) : ∀ (l : List (List Nat)) (x : Seen), q ∈ l →
    (l.foldl (Seen.next p) x).Has q s
  | q' :: l, x, hm => by
    rcases List.mem_cons.1 hm with rfl | hm
    · exact Seen.fold_has l _ (Seen.next_new h)
    · exact Seen.fold_new h l _ hm

theorem blockAxis_spec (hp : PlanOk F p S) {b : Nat} {w : Nat → Rat} (hw : ∀ a < 5, F.is (w a)) (hb : InBlock r b w) :
    ∀ (l d : List Nat), p.ax = d ++ l → ∀ x : Seen × Bool, x.1.Has (d.map (p.bandAt w)) (S w) → (x.2 = true → x.1.one = some (S w)) →
      let y := l.foldl (blockAxis p r b) x
      y.1.Has (p.ax.map (p.bandAt w)) (S w) ∧ (y.2 = true → y.1.one = some (S w)) ∨ (y.2 = false ∧ y.1.mixed = true)
  | [], d, hd, x, h, hf => by rw [List.append_nil] at hd; subst hd; exact Or.inl ⟨h, hf⟩
  | a :: l, d, hd, x, h, hf => by
    have ha : a < 5 := (hp.axes.2 a (by rw [hd]; simp)).1
    have hd' : p.ax = (d ++ [a]) ++ l := by rw [hd, List.append_assoc]; rfl
    rw [List.foldl_cons]
    -- when it is done or mixed nothing changes any more
    have stay : ∀ (l : List Nat), (x.2 || x.1.mixed) = true → l.foldl (blockAxis p r b) x = x := by
      intro l hs
      induction l with
      | nil => rfl
      | cons a l ih => rw [List.foldl_cons, show blockAxis p r b x a = x by unfold blockAxis; rw [ite_eq_left hs]]; exact ih
    by_cases hs : (x.2 || x.1.mixed) = true
    · rw [show blockAxis p r b x a = x by unfold blockAxis; rw [ite_eq_left hs]]
      dsimp only
      rw [stay l hs]
      by_cases h2 : x.2 = true
      · exact Or.inl ⟨Or.inr (Or.inl (hf h2)), hf⟩
      · rw [Bool.eq_false_iff.2 h2, Bool.false_or] at hs
        exact Or.inr ⟨Bool.eq_false_iff.2 h2, hs⟩
    · refine blockAxis_spec hp hw hb l (d ++ [a]) hd' _ ?_ ?_
      · unfold blockAxis
        rw [ite_eq_right hs]
        dsimp only
        simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hs
        rcases h with h | h | h
        · rw [hs.2] at h; cases h
        · exact Seen.fold_has _ _ (Or.inr (Or.inl h))
        · refine Seen.fold_new ?_ _ _ ?_
          · exact known_right hp hw hd'
          · obtain ⟨h1, h2, _⟩ := block_bands_spec p hb ha
            rw [List.mem_flatMap]
            exact ⟨_, h, List.mem_map.2 ⟨p.bandAt w a, mem_upTo.2 ⟨h1, h2⟩, by simp⟩⟩
      · unfold blockAxis
        rw [ite_eq_right hs]
        dsimp only
        intro hy
        rw [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff] at hy
        simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hs
        have key : ∀ y : Seen, y.Has ((d ++ [a]).map (p.bandAt w)) (S w) → y.mixed = false → y.to = [] → y.one = some (S w) := by
          intro y hy h1 h2
          rcases hy with hy | hy | hy
          · rw [h1] at hy; cases hy
          · exact hy
          · rw [h2] at hy; cases hy
        refine key _ ?_ hy.1 hy.2
        rcases h with h | h | h
        · rw [hs.2] at h; cases h
        · exact Seen.fold_has _ _ (Or.inr (Or.inl h))
        · refine Seen.fold_new ?_ _ _ ?_
          · exact known_right hp hw hd'
          · obtain ⟨h1, h2, _⟩ := block_bands_spec p hb ha
            rw [List.mem_flatMap]
            exact ⟨_, h, List.mem_map.2 ⟨p.bandAt w a, mem_upTo.2 ⟨h1, h2⟩, by simp⟩⟩

theorem blockLast_spec {s : Nat} : ∀ (l : List Nat) (x : Option Nat × Bool), (x.2 = true ∨ x.1 = some s ∨ s ∈ l) →
    (l.foldl blockLast x).2 = true ∨ (l.foldl blockLast x).1 = some s
  | [], x, h => by simpa using h
  | c :: l, x, h => by
    rw [List.foldl_cons]
    apply blockLast_spec l
    unfold blockLast
    dsimp only
    rcases h with h | h | h
    · left; rw [h]; rfl
    · right; left; rw [h]; rfl
    · rcases List.mem_cons.1 h with rfl | h
      · by_cases e : x.1.getD s = s
        · right; left; rw [e]
        · left; simp [e]
      · exact Or.inr (Or.inr h)

/-- **Whole blocks**: what `block_states` says about a block is right for every cell in it -/
theorem blockState_spec (hp : PlanOk F p S) {b : Nat} {w : Nat → Rat} (hw : ∀ a < 5, F.is (w a)) (hb : InBlock r b w) {s : Nat}
    (h : blockState p r b = some s) : S w = s := by
  have h0 := blockAxis_spec hp hw hb p.ax [] rfl (⟨[[]], none, false⟩, false) (Or.inr (Or.inr (by simp))) (by simp)
  unfold blockState at h
  dsimp only at h h0
  generalize p.ax.foldl (blockAxis p r b) (⟨[[]], none, false⟩, false) = x at h h0
  split at h
  · rename_i h1
    rcases h0 with h0 | h0
    · rw [h0.2 h1] at h; exact Option.some.inj h
    · rw [h0.1] at h1; cases h1
  · split at h
    · cases h
    · split at h
      · cases h
      · rename_i h3
        have := blockLast_spec (s := S w) (x.1.to.flatMap fun q => (upTo (blockLo p r C b) (blockHi p r C b)).map fun j => p.row q j) (x.1.one, x.1.mixed) ?_
        · rcases this with h4 | h4
          · exact absurd h4 h3
          · rw [h4] at h; exact Option.some.inj h
        · rcases h0 with ⟨h0 | h0 | h0, _⟩ | h0
          · exact Or.inl h0
          · exact Or.inr (Or.inl h0)
          · right; right
            obtain ⟨h1, h2, _⟩ := block_bands_spec p hb (a := C) (by decide)
            exact List.mem_flatMap.2 ⟨_, h0, List.mem_map.2 ⟨p.bandAt w C, mem_upTo.2 ⟨h1, h2⟩, hp.row w hw⟩⟩
          · exact Or.inl h0.2

/-! ### Cells -/

/-- the surface state is known for lane `k`, or it is `NONE` and `idx` has the right bands -/
def Lane (p : Plan) (S : (Nat → Rat) → Nat) (d l : List Nat) (w : Nat → Rat) (q : List Nat) (s : Nat) : Prop :=
  (s = S w ∧ s ≠ NONE ∧ q.length = d.length ∧ ∀ t ∈ exts p.ne l, ∀ j ≤ p.ne C, p.row (q ++ t) j = s) ∨ (s = NONE ∧ q = d.map (p.bandAt w))

/-- `find_bands` finds the right band for a lane that isn't known yet, and one of those of the block for the others -/
theorem findBands_spec (hp : PlanOk F p S) {n : Nat} {v : Nat → Cell → Rat} {d : Cell → Int} (hr : r.Sound v d) {b : Nat} {c : Nat → Cell}
    {k : Nat} (hk : k < n) (hc : (c k).InTile) (hb : (c k).block = b) (hw : ∀ a < 5, F.is (v a (c k))) {a : Nat} (ha : a < 5) (state : Array Nat) :
    let j := findBands n p r v c a (blockLo p r a b) (blockHi p r a b) state k
    j ≤ p.ne a ∧ (lane state k = NONE → j = p.bandAt (fun a => v a (c k)) a) := by
  have hin : InBlock r b fun a => v a (c k) := fun a ha => by rw [← hb]; exact hr.block a ha (c k) hc
  obtain ⟨h1, h2, h3⟩ := block_bands_spec p hin ha
  generalize blockLo p r a b = l at *
  generalize blockHi p r a b = h at *
  have hlh := Nat.le_trans h1 h2
  rw [← reached_eq] at h1 h2 ⊢
  have full : band (v a (c k)) (p.e a) l h = reached (p.e a) (v a (c k)) := band_part (hp.edge a ha _ (hw a ha)) h1 h2 h3
  -- a range where both ends are in the same band
  have squeeze : ∀ (s : Cell → Span) (y : Rat), (s (c k)).has (v a (c k)) → (s (c k)).has y → lane state k = NONE →
      (band (s (c k)).lo (p.e a) l h != band (s (c k)).hi (p.e a) l h && lane state k == NONE) = false →
      band y (p.e a) l h = reached (p.e a) (v a (c k)) := by
    intro s y h4 h5 h6 h7
    rw [h6] at h7
    simp only [beq_self_eq_true, Bool.and_true, bne_eq_false_iff_eq] at h7
    rw [← full]
    have g1 := band_mono h4.1 (p.e a) l h; have g2 := band_mono h4.2 (p.e a) l h
    have g3 := band_mono h5.1 (p.e a) l h; have g4 := band_mono h5.2 (p.e a) l h
    omega
  have none_differs : ∀ (s : Cell → Span), anyLane n (fun k => band (s (c k)).lo (p.e a) l h != band (s (c k)).hi (p.e a) l h && lane state k == NONE) = false →
      (band (s (c k)).lo (p.e a) l h != band (s (c k)).hi (p.e a) l h && lane state k == NONE) = false := by
    intro s h4
    unfold anyLane at h4
    rw [List.any_eq_false] at h4
    exact Bool.eq_false_iff.2 (h4 k (List.mem_range.2 hk))
  have lo_in : ∀ {s : Span} {y : Rat}, s.has y → s.has s.lo := fun h => ⟨Rat.le_refl, Rat.le_trans h.1 h.2⟩
  have le : ∀ y, band y (p.e a) l h ≤ p.ne a := fun y => Nat.le_trans (band_le _ _ hlh) h3
  dsimp only
  unfold findBands
  dsimp only
  split
  · split
    · split
      · rename_i h5
        rw [Bool.and_eq_true, Bool.not_eq_true'] at h5
        exact ⟨le _, fun h6 => squeeze _ _ (hr.coarse a ha _ hc) (lo_in (hr.coarse a ha _ hc)) h6 (none_differs _ h5.2)⟩
      · refine ⟨le _, fun h6 => ?_⟩
        dsimp only
        split
        · exact full
        · rename_i h7
          exact squeeze _ _ (hr.all a ha _ hc).1 (hr.all a ha _ hc).2 h6 (Bool.eq_false_iff.2 h7)
    · rename_i h5
      exact ⟨le _, fun h6 => squeeze _ _ (hr.rough a ha _ hc) (lo_in (hr.rough a ha _ hc)) h6 (none_differs _ (Bool.eq_false_iff.2 h5))⟩
  · exact ⟨Nat.le_trans hlh h3, fun _ => by dsimp only; omega⟩

theorem exts_length {n : Nat → Nat} : ∀ {l s : List Nat}, s ∈ exts n l → s.length = l.length
  | [], s, h => by simp [exts] at h; subst h; rfl
  | a :: l, [], h => by simp [exts] at h
  | a :: l, j :: s, h => by rw [List.length_cons, List.length_cons, exts_length (mem_exts.1 h).2]

theorem cellRound_spec (hp : PlanOk F p S) {n : Nat} {v : Nat → Cell → Rat} {dep : Cell → Int} (hr : r.Sound v dep) {b : Nat} {c : Nat → Cell}
    {k : Nat} (hk : k < n) (hc : (c k).InTile) (hb : (c k).block = b) (hw : ∀ a < 5, F.is (v a (c k))) :
    ∀ (l d : List Nat), p.ax = d ++ l → ∀ x : Array (List Nat) × Array Nat, Lane p S d l (fun a => v a (c k)) (lane x.1 k) (lane x.2 k) →
      let y := l.foldl (cellRound n p r v b c) x
      lane y.2 k = S (fun a => v a (c k)) ∨ (lane y.2 k = NONE ∧ lane y.1 k = p.ax.map (p.bandAt fun a => v a (c k)))
  | [], d, hd, x, h => by
    rw [List.append_nil] at hd
    rcases h with h | h
    · exact Or.inl h.1
    · rw [hd]; exact Or.inr h
  | a :: l, d, hd, x, h => by
    have hd' : p.ax = (d ++ [a]) ++ l := by rw [hd, List.append_assoc]; rfl
    have ha : a < 5 := (hp.axes.2 a (by rw [hd]; simp)).1
    have hdrop : p.ax.drop (d.length + 1) = l := by
      rw [hd', List.drop_left' (by simp)]
    rw [List.foldl_cons]
    by_cases hs : anyLane n (lane x.2 · == NONE) = true
    · refine cellRound_spec hp hr hk hc hb hw l (d ++ [a]) hd' _ ?_
      unfold cellRound
      rw [ite_eq_left hs]
      dsimp only
      rw [lane_lanes hk, lane_lanes hk, lane_lanes hk]
      obtain ⟨h1, h2⟩ := findBands_spec hp hr hk hc hb hw ha x.2
      generalize findBands n p r v c a (blockLo p r a b) (blockHi p r a b) x.2 k = j at h1 h2
      rcases h with ⟨h3, h4, h5, h6⟩ | ⟨h3, h4⟩
      · left
        have : p.known (lane x.1 k ++ [j]) = lane x.2 k := by
          refine hp.known_all _ _ ?_
          rw [List.length_append, h5, List.length_singleton, hdrop]
          intro t ht i hi
          rw [List.append_assoc]
          exact h6 (j :: t) (mem_exts.2 ⟨h1, ht⟩) i hi
        refine ⟨by rw [this, h3], by rw [this]; exact h4, by simp [h5], ?_⟩
        intro t ht i hi
        rw [this, List.append_assoc]
        exact h6 (j :: t) (mem_exts.2 ⟨h1, ht⟩) i hi
      · rw [h4, h2 h3]
        have e : d.map (p.bandAt fun a => v a (c k)) ++ [p.bandAt (fun a => v a (c k)) a] = (d ++ [a]).map (p.bandAt fun a => v a (c k)) := by simp
        rw [e]
        by_cases hn : p.known ((d ++ [a]).map (p.bandAt fun a => v a (c k))) = NONE
        · exact Or.inr ⟨hn, rfl⟩
        · refine Or.inl ⟨known_right hp hw hd' hn, hn, by simp, ?_⟩
          intro t ht i hi
          exact hp.known _ hn t (by rw [List.length_map, List.length_append, List.length_singleton, hdrop]; exact ht) i hi
    · have same : ∀ l : List Nat, l.foldl (cellRound n p r v b c) x = x := by
        intro l
        induction l with
        | nil => rfl
        | cons a l ih => rw [List.foldl_cons, show cellRound n p r v b c x a = x by unfold cellRound; rw [ite_eq_right hs]]; exact ih
      rw [show cellRound n p r v b c x a = x by unfold cellRound; rw [ite_eq_right hs], same]
      have : ¬ lane x.2 k = NONE := by
        intro h1
        apply hs
        unfold anyLane
        rw [List.any_eq_true]
        exact ⟨k, List.mem_range.2 hk, by simp [h1]⟩
      rcases h with h | h
      · exact Or.inl h.1
      · exact absurd h.1 this

theorem has_le {x : Span} {y : Rat} (h : x.has y) (e : Rat) : (e ≤ x.lo → e ≤ y) ∧ (e ≤ y → e ≤ x.hi) := ⟨fun h1 => Rat.le_trans h1 h.1, fun h1 => Rat.le_trans h1 h.2⟩

/-- the loop of `settle`: after `m` edges it has the state for the bands up to `m`, if it is still asking -/
theorem settle_loop {q : List Nat} {x : Span} {y : Rat} (hx : x.has y) (hs : (p.e C).Pairwise fun a b => b ≤ y → a ≤ y) :
    ∀ m ≤ p.ne C, let z := (List.range m).foldl (settleEdge p q x) (p.row q 0, p.row q 0, true)
      z.1 = p.row q m ∧ (z.2.2 = true → z.2.1 = p.row q (min (reached (p.e C) y) m))
  | 0, _ => by simp
  | m + 1, hm => by
    have ih := settle_loop (q := q) hx hs m (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize (List.range m).foldl (settleEdge p q x) (p.row q 0, p.row q 0, true) = z at *
    obtain ⟨h1, h2⟩ := ih
    have hc := count_first (p := fun e : Rat => decide (e ≤ y)) (l := p.e C) (hs.imp fun {a b} h => by simpa using h) m (by unfold Plan.ne at hm; omega)
    have hlt : m < (p.e C).length := by unfold Plan.ne at hm; omega
    rw [decide_eq_true_eq, show (p.e C)[m] = (p.e C).getD m 0 by simp [hlt]] at hc
    change _ ↔ m < reached (p.e C) y at hc
    obtain ⟨g1, g2⟩ := has_le hx ((p.e C).getD m 0)
    unfold settleEdge
    dsimp only
    split
    · rename_i h3
      refine ⟨by rw [h3], fun h4 => ?_⟩
      rw [h2 h4]
      by_cases h5 : reached (p.e C) y ≤ m
      · rw [Nat.min_eq_left h5, Nat.min_eq_left (by omega)]
      · rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega), h3, h1]
    · refine ⟨rfl, fun h4 => ?_⟩
      dsimp only at h4 ⊢
      rw [Bool.and_eq_true, beq_iff_eq, decide_eq_decide] at h4
      split
      · rename_i h5
        rw [Nat.min_eq_right (by have := hc.1 (g1 h5); omega)]
      · rename_i h5
        have h6 : ¬ m < reached (p.e C) y := fun h => h5 (h4.2.2 (g2 (hc.2 h)))
        rw [h2 h4.1, Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]

/-- `settle` only gives a lane the right state -/
theorem settle_spec (hp : PlanOk F p S) {n k : Nat} (hk : k < n) {w : Nat → Rat} (hw : ∀ a < 5, F.is (w a)) {idx : Array (List Nat)} {x : Nat → Span}
    {state : Array Nat} (hx : lane state k = NONE → (x k).has (w C)) (h : lane state k = S w ∨ (lane state k = NONE ∧ lane idx k = p.ax.map (p.bandAt w))) :
    lane (settle n p idx x state) k = S w ∨ (lane (settle n p idx x state) k = NONE ∧ lane idx k = p.ax.map (p.bandAt w)) := by
  have hs := hp.edge C (by decide) (w C) (hw C (by decide))
  unfold settle
  cases hf : (List.range n).find? (lane state · == NONE) with
  | none => exact h
  | some f =>
    dsimp only
    by_cases h1 : ((List.range n).all fun k => lane state k != NONE || lane idx k == lane idx f) = true
    · rw [ite_eq_left h1, lane_lanes hk]
      by_cases h0 : lane state k = NONE
      · have h := h.resolve_left fun h => hp.state w (by rw [← h, h0])
        have hr := hp.row w hw
        rw [← h.2, ← reached_eq] at hr
        rw [List.all_eq_true] at h1
        have h1 := h1 k (List.mem_range.2 hk)
        simp only [h0, bne_self_eq_false, Bool.false_or, beq_iff_eq] at h1
        rw [← h1, h0, beq_self_eq_true]
        have := (settle_loop (p := p) (q := lane idx k) (hx h0) hs (p.ne C) (Nat.le_refl _)).2
        split
        · rename_i h2
          left
          rw [this h2, Nat.min_eq_left (show reached (p.e C) (w C) ≤ p.ne C from List.countP_le_length), hr]
        · exact Or.inr ⟨rfl, h.2⟩
      · have h := h.resolve_right fun h => h0 h.1
        left
        have : ∀ (l : List Nat) (y : Nat × Nat × Bool), y.2.2 = false → (l.foldl (settleEdge p (lane idx f) (x k)) y).2.2 = false := by
          intro l
          induction l with
          | nil => exact fun _ h => h
          | cons a l ih =>
            intro y hy; rw [List.foldl_cons]; apply ih
            unfold settleEdge; dsimp only; split
            · exact hy
            · dsimp only; rw [hy]; rfl
        rw [this _ _ (by simp [h0])]
        exact h
    · rw [ite_eq_right h1, lane_lanes hk]
      by_cases h0 : lane state k = NONE
      · have h := h.resolve_left fun h => hp.state w (by rw [← h, h0])
        have hx := hx h0
        have hr := hp.row w hw
        rw [← h.2, ← reached_eq] at hr
        rw [ite_eq_left h0]
        split
        · rename_i h2
          left
          rw [List.all_eq_true] at h2
          have := h2 (reached (p.e C) (w C)) (mem_upTo.2 (by
            rw [show p.ne C = (p.e C).length from rfl, ← band_all]
            exact ⟨band_mono hx.1 _ _ _, band_mono hx.2 _ _ _⟩))
          rw [beq_iff_eq] at this
          rw [← this, hr]
        · exact Or.inr h
      · rw [ite_eq_right h0]
        exact Or.inl (h.resolve_right fun h => h0 h.1)

/-- **Cells**: `cell_states` gives every cell of a vector its right state on the surface, or leaves it to cubiomes -/
theorem cellStates_spec (hp : PlanOk F p S) {n : Nat} {v : Nat → Cell → Rat} {dep : Cell → Int} (hr : r.Sound v dep) {b : Nat} {c : Nat → Cell}
    {k : Nat} (hk : k < n) (hc : (c k).InTile) (hb : (c k).block = b) (hw : ∀ a < 5, F.is (v a (c k))) :
    lane (cellStates n p r v b c) k = S (fun a => v a (c k)) ∨ lane (cellStates n p r v b c) k = NONE := by
  have hin : InBlock r b fun a => v a (c k) := fun a ha => by rw [← hb]; exact hr.block a ha (c k) hc
  unfold cellStates
  dsimp only
  -- the values other than continentalness
  have h0 : ∀ x : Array (List Nat) × Array Nat, x = (if p.ax.all fun a => blockLo p r a b == blockHi p r a b then (lanes n fun _ => p.ax.map (blockLo p r · b), lanes n fun _ => NONE)
      else p.ax.foldl (cellRound n p r v b c) (lanes n fun _ => [], lanes n fun _ => NONE)) →
      lane x.2 k = S (fun a => v a (c k)) ∨ (lane x.2 k = NONE ∧ lane x.1 k = p.ax.map (p.bandAt fun a => v a (c k))) := by
    intro x hx
    rw [hx]
    split
    · rename_i h1
      refine Or.inr ⟨lane_lanes hk _, ?_⟩
      rw [lane_lanes hk]
      rw [List.all_eq_true] at h1
      refine List.map_congr_left fun a ha => ?_
      have h2 := beq_iff_eq.1 (h1 a ha)
      obtain ⟨h3, h4, _⟩ := block_bands_spec p hin (hp.axes.2 a ha).1
      omega
    · exact cellRound_spec hp hr hk hc hb hw p.ax [] rfl _ (Or.inr ⟨lane_lanes hk _, lane_lanes hk _⟩)
  generalize (if p.ax.all fun a => blockLo p r a b == blockHi p r a b then (lanes n fun _ => p.ax.map (blockLo p r · b), lanes n fun _ => NONE)
      else p.ax.foldl (cellRound n p r v b c) (lanes n fun _ => [], lanes n fun _ => NONE)) = x at *
  have h0 := h0 x rfl
  split
  · exact h0.imp_right (·.1)
  · -- and then continentalness
    have h1 : ∀ (l : List (Cell → Span)), (∀ y ∈ l, y ∈ r.steps) → ∀ s : Array Nat, (lane s k = S (fun a => v a (c k)) ∨ (lane s k = NONE ∧ lane x.1 k = p.ax.map (p.bandAt fun a => v a (c k)))) →
        let z := l.foldl (fun s y => settle n p x.1 (fun k => y (c k)) s) s
        lane z k = S (fun a => v a (c k)) ∨ (lane z k = NONE ∧ lane x.1 k = p.ax.map (p.bandAt fun a => v a (c k))) := by
      intro l
      induction l with
      | nil => exact fun _ _ h => h
      | cons y l ih =>
        intro hl s h
        rw [List.foldl_cons]
        exact ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)) _ (settle_spec hp hk hw (fun _ => hr.steps y (hl y List.mem_cons_self) (c k) hc) h)
    have h2 := settle_spec hp hk hw (x := fun k => r.all C (c k)) (fun _ => (hr.all C (by decide) (c k) hc).1) (h1 r.steps (fun _ h => h) x.2 h0)
    generalize settle n p x.1 (fun k => r.all C (c k)) _ = s at *
    refine (settle_spec hp hk hw (x := fun k => let w := if lane s k = NONE then v C (c k) else r.value C (c k); ⟨w, w⟩) ?_ h2).imp_right (·.1)
    intro h3
    dsimp only
    rw [ite_eq_left h3]
    exact ⟨Rat.le_refl, Rat.le_refl⟩

end MeasureProof
