/-! # Rows of cells as 64 bit numbers

`span`, `blockRow` and `rowBlocks` are the functions of the same names in measure.c. Bit `i` of a number is cell `i` of a
row, or block `i` of a tile. -/

namespace MeasureProof

/-- a `uint64_t` -/
abbrev Row := BitVec 64

/-- one round of the loop in `span`, for `k` = 1, 2, 4, ... The numbers are `a`, `l`, `b`, `r` in C -/
def spanStep (x : Row × Row × Row × Row) (k : Nat) : Row × Row × Row × Row :=
  let (a, l, b, r) := x
  (a ||| (l &&& (a <<< k)), l &&& (l <<< k), b ||| (r &&& (b >>> k)), r &&& (r >>> k))

/-- `span`: the cells of a row that connect to `s` through `m` -/
def span (s m : Row) : Row :=
  let a := s &&& m
  if a = 0 then 0
  else
    let x := [1, 2, 4, 8, 16, 32].foldl spanStep (a, m, a, m)
    x.1 ||| x.2.2.1

/-- `block_row`: the cells of a row that are in some blocks of it (`b` is under 256) -/
def blockRow (b : Row) : Row :=
  let b := (b ||| b <<< 28) &&& 0x0000000f0000000f#64
  let b := (b ||| b <<< 14) &&& 0x0003000300030003#64
  let b := (b ||| b <<< 7) &&& 0x0101010101010101#64
  b * 0xff#64

/-- `row_blocks`: the blocks that some cells of a row are in -/
def rowBlocks (c : Row) : Row :=
  let c := c ||| c >>> 4
  let c := c ||| c >>> 2
  let c := c ||| c >>> 1
  ((c &&& 0x0101010101010101#64) * 0x0102040810204080#64) >>> 56

/-! ## What they do -/

/-- all cells from `i` to `j` are in `m` -/
def Run (m : Row) (i j : Nat) : Prop := ∀ k, min i j ≤ k → k ≤ max i j → m.getLsbD k = true

/-- After rounds that look `n` cells far: `a` are the cells with one of `s` less than `n` below, connected through `m` -/
def Up (m s : Row) (n : Nat) (a l : Row) : Prop :=
  (∀ i, a.getLsbD i = true ↔ ∃ d, d < n ∧ d ≤ i ∧ s.getLsbD (i - d) = true ∧ ∀ e, e ≤ d → m.getLsbD (i - e) = true) ∧
  (∀ i, l.getLsbD i = true ↔ n ≤ i + 1 ∧ ∀ e, e < n → m.getLsbD (i - e) = true)

/-- the same for one of `s` above -/
def Down (m s : Row) (n : Nat) (b r : Row) : Prop :=
  (∀ i, b.getLsbD i = true ↔ ∃ d, d < n ∧ s.getLsbD (i + d) = true ∧ ∀ e, e ≤ d → m.getLsbD (i + e) = true) ∧
  (∀ i, r.getLsbD i = true ↔ ∀ e, e < n → m.getLsbD (i + e) = true)

theorem Up.step {m s a l : Row} {n : Nat} (hn : 0 < n) (h : Up m s n a l) :
    Up m s (2 * n) (a ||| (l &&& (a <<< n))) (l &&& (l <<< n)) := by
  obtain ⟨ha, hl⟩ := h
  constructor
  · intro i
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, ha, hl]
    constructor
    · rintro (⟨d, h1, h2, h3, h4⟩ | ⟨⟨h1, h2⟩, ⟨h3, h4⟩, d, h5, h6, h7, h8⟩)
      · exact ⟨d, by omega, h2, h3, h4⟩
      · refine ⟨d + n, by omega, by omega, by rw [show i - (d + n) = i - n - d by omega]; exact h7, ?_⟩
        intro e he
        by_cases hen : e < n
        · exact h2 e hen
        · rw [show i - e = i - n - (e - n) by omega]; exact h8 _ (by omega)
    · rintro ⟨d, h1, h2, h3, h4⟩
      by_cases hd : d < n
      · exact Or.inl ⟨d, hd, h2, h3, h4⟩
      · have hi : i < 64 := by
          have := h4 0 (by omega)
          exact BitVec.lt_of_getLsbD this
        refine Or.inr ⟨⟨by omega, fun e he => h4 e (by omega)⟩, ⟨hi, by omega⟩, d - n, by omega, by omega, ?_, ?_⟩
        · rw [show i - n - (d - n) = i - d by omega]; exact h3
        · intro e he
          rw [show i - n - e = i - (n + e) by omega]; exact h4 _ (by omega)
  · intro i
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not, hl]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩
      refine ⟨by omega, fun e he => ?_⟩
      by_cases hen : e < n
      · exact h2 e hen
      · rw [show i - e = i - n - (e - n) by omega]; exact h6 _ (by omega)
    · rintro ⟨h1, h2⟩
      have hi : i < 64 := BitVec.lt_of_getLsbD (h2 0 (by omega))
      refine ⟨⟨by omega, fun e he => h2 e (by omega)⟩, ⟨hi, by omega⟩, by omega, fun e he => ?_⟩
      rw [show i - n - e = i - (n + e) by omega]; exact h2 _ (by omega)

theorem Down.step {m s b r : Row} {n : Nat} (hn : 0 < n) (h : Down m s n b r) :
    Down m s (2 * n) (b ||| (r &&& (b >>> n))) (r &&& (r >>> n)) := by
  obtain ⟨hb, hr⟩ := h
  constructor
  · intro i
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, Bool.or_eq_true, Bool.and_eq_true, hb, hr]
    constructor
    · rintro (⟨d, h1, h3, h4⟩ | ⟨h2, d, h5, h7, h8⟩)
      · exact ⟨d, by omega, h3, h4⟩
      · refine ⟨n + d, by omega, by rw [show i + (n + d) = n + i + d by omega]; exact h7, fun e he => ?_⟩
        by_cases hen : e < n
        · exact h2 e hen
        · rw [show i + e = n + i + (e - n) by omega]; exact h8 _ (by omega)
    · rintro ⟨d, h1, h3, h4⟩
      by_cases hd : d < n
      · exact Or.inl ⟨d, hd, h3, h4⟩
      · refine Or.inr ⟨fun e he => h4 e (by omega), d - n, by omega, ?_, fun e he => ?_⟩
        · rw [show n + i + (d - n) = i + d by omega]; exact h3
        · rw [show n + i + e = i + (n + e) by omega]; exact h4 _ (by omega)
  · intro i
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, Bool.and_eq_true, hr]
    constructor
    · rintro ⟨h2, h6⟩ e he
      by_cases hen : e < n
      · exact h2 e hen
      · rw [show i + e = n + i + (e - n) by omega]; exact h6 _ (by omega)
    · intro h2
      exact ⟨fun e he => h2 e (by omega), fun e he => by rw [show n + i + e = i + (n + e) by omega]; exact h2 _ (by omega)⟩

/-- `span` gives the cells that are connected to a cell of `s` through cells of `m` in the same row -/
theorem span_spec (s m : Row) (i : Nat) :
    (span s m).getLsbD i = true ↔ ∃ j, s.getLsbD j = true ∧ Run m i j := by
  have u0 : Up m (s &&& m) 1 (s &&& m) m := by
    constructor
    · intro i
      constructor
      · intro h
        refine ⟨0, by omega, by omega, h, fun e he => ?_⟩
        obtain rfl : e = 0 := by omega
        simp only [BitVec.getLsbD_and, Bool.and_eq_true] at h
        exact h.2
      · rintro ⟨d, h1, _, h2, _⟩
        obtain rfl : d = 0 := by omega
        exact h2
    · intro i
      constructor
      · intro h
        refine ⟨by omega, fun e he => ?_⟩
        obtain rfl : e = 0 := by omega
        exact h
      · rintro ⟨_, h⟩; exact h 0 (by omega)
  have d0 : Down m (s &&& m) 1 (s &&& m) m := by
    constructor
    · intro i
      constructor
      · intro h
        refine ⟨0, by omega, h, fun e he => ?_⟩
        obtain rfl : e = 0 := by omega
        simp only [BitVec.getLsbD_and, Bool.and_eq_true] at h
        exact h.2
      · rintro ⟨d, h1, h2, _⟩
        obtain rfl : d = 0 := by omega
        exact h2
    · intro i
      constructor
      · intro h e he
        obtain rfl : e = 0 := by omega
        exact h
      · intro h; exact h 0 (by omega)
  have hu := (((((u0.step (by omega)).step (by omega)).step (by omega)).step (by omega)).step (by omega)).step (by omega)
  have hd := (((((d0.step (by omega)).step (by omega)).step (by omega)).step (by omega)).step (by omega)).step (by omega)
  have key : (span s m).getLsbD i = true ↔
      (∃ d, d < 64 ∧ d ≤ i ∧ (s &&& m).getLsbD (i - d) = true ∧ ∀ e, e ≤ d → m.getLsbD (i - e) = true) ∨
      (∃ d, d < 64 ∧ (s &&& m).getLsbD (i + d) = true ∧ ∀ e, e ≤ d → m.getLsbD (i + e) = true) := by
    by_cases h0 : s &&& m = 0
    · simp [span, h0]
    · rw [← hu.1 i, ← hd.1 i]
      simp only [span, h0, ite_false, List.foldl, spanStep, BitVec.getLsbD_or, Bool.or_eq_true]
  rw [key]
  constructor
  · rintro (⟨d, _, h1, h2, h3⟩ | ⟨d, _, h2, h3⟩)
    · simp only [BitVec.getLsbD_and, Bool.and_eq_true] at h2
      refine ⟨i - d, h2.1, fun k h4 h5 => ?_⟩
      rw [show k = i - (i - k) by omega]; exact h3 _ (by omega)
    · simp only [BitVec.getLsbD_and, Bool.and_eq_true] at h2
      refine ⟨i + d, h2.1, fun k h4 h5 => ?_⟩
      rw [show k = i + (k - i) by omega]; exact h3 _ (by omega)
  · rintro ⟨j, h1, h2⟩
    have hj : j < 64 := BitVec.lt_of_getLsbD h1
    have hi : i < 64 := BitVec.lt_of_getLsbD (h2 i (by omega) (by omega))
    have hmj := h2 j (by omega) (by omega)
    by_cases hij : j ≤ i
    · refine Or.inl ⟨i - j, by omega, by omega, ?_, fun e he => h2 _ (by omega) (by omega)⟩
      rw [show i - (i - j) = j by omega]; simp [h1, hmj]
    · refine Or.inr ⟨j - i, by omega, ?_, fun e he => h2 _ (by omega) (by omega)⟩
      rw [show i + (j - i) = j by omega]; simp [h1, hmj]

private theorem blockRow_8 : ∀ b : BitVec 8, ∀ i : Fin 64,
    (blockRow (b.zeroExtend 64)).getLsbD i.val = b.getLsbD (i.val / 8) := by decide +kernel

/-- `block_row` gives the cells whose block is in `x`, for the lowest 8 bits of `x` -/
theorem blockRow_spec (x : Row) (i : Nat) :
    (blockRow (x &&& 0xff)).getLsbD i = (decide (i < 64) && x.getLsbD (i / 8)) := by
  have h : x &&& 0xff = (x.setWidth 8).zeroExtend 64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    have : (0xff : Row).getLsbD k = decide (k < 8) := by
      have := (by decide +kernel : ∀ k : Fin 64, (0xff : Row).getLsbD k.val = decide (k.val < 8)) ⟨k, hk⟩
      exact this
    simp only [BitVec.getLsbD_and, this, BitVec.getLsbD_setWidth, hk]
    by_cases h8 : k < 8 <;> simp [h8]
  by_cases hi : i < 64
  · have := blockRow_8 (x.setWidth 8) ⟨i, hi⟩
    rw [h, this]
    simp [hi, show i / 8 < 8 by omega]
  · rw [BitVec.getLsbD_of_ge _ _ (by omega)]; simp [hi]

private theorem gather_8 : ∀ b : BitVec 8,
    ((blockRow (b.zeroExtend 64) &&& 0x0101010101010101#64) * 0x0102040810204080#64) >>> 56 = b.zeroExtend 64 := by
  decide +kernel

private theorem ones_8 : ∀ i : Fin 64, (0x0101010101010101#64).getLsbD i.val = decide (i.val % 8 = 0) := by decide +kernel

/-- `row_blocks` gives the blocks that have a cell in `c` -/
theorem rowBlocks_spec (c : Row) (k : Nat) :
    (rowBlocks c).getLsbD k = true ↔ k < 8 ∧ ∃ i, i / 8 = k ∧ c.getLsbD i = true := by
  let c1 := c ||| c >>> 4
  let c2 := c1 ||| c1 >>> 2
  let c3 := c2 ||| c2 >>> 1
  have h3 : ∀ i, c3.getLsbD i = true ↔ ∃ e, e < 8 ∧ c.getLsbD (i + e) = true := by
    intro i
    simp only [c3, c2, c1, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, Bool.or_eq_true]
    constructor
    · rintro (((h | h) | (h | h)) | ((h | h) | (h | h)))
      · exact ⟨0, by omega, by simpa using h⟩
      · exact ⟨4, by omega, by rwa [Nat.add_comm]⟩
      · exact ⟨2, by omega, by rwa [Nat.add_comm]⟩
      · exact ⟨6, by omega, by rw [show i + 6 = 4 + (2 + i) by omega]; exact h⟩
      · exact ⟨1, by omega, by rwa [Nat.add_comm]⟩
      · exact ⟨5, by omega, by rw [show i + 5 = 4 + (1 + i) by omega]; exact h⟩
      · exact ⟨3, by omega, by rw [show i + 3 = 2 + (1 + i) by omega]; exact h⟩
      · exact ⟨7, by omega, by rw [show i + 7 = 4 + (2 + (1 + i)) by omega]; exact h⟩
    · rintro ⟨e, he, h⟩
      have : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 ∨ e = 6 ∨ e = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp at h; simp [h]
      · rw [show i + 1 = 1 + i by omega] at h; simp [h]
      · rw [show i + 2 = 2 + i by omega] at h; simp [h]
      · rw [show i + 3 = 2 + (1 + i) by omega] at h; simp [h]
      · rw [show i + 4 = 4 + i by omega] at h; simp [h]
      · rw [show i + 5 = 4 + (1 + i) by omega] at h; simp [h]
      · rw [show i + 6 = 4 + (2 + i) by omega] at h; simp [h]
      · rw [show i + 7 = 4 + (2 + (1 + i)) by omega] at h; simp [h]
  let b : BitVec 8 := BitVec.ofBoolListLE ((List.range 8).map fun k => c3.getLsbD (8 * k))
  have hb : ∀ k, k < 8 → b.getLsbD k = c3.getLsbD (8 * k) := by
    intro k hk
    have h := BitVec.getLsbD_ofBoolListLE (bs := (List.range 8).map fun k => c3.getLsbD (8 * k)) (i := k)
    refine Eq.trans h ?_
    simp [List.getD, hk]
  have hm : c3 &&& 0x0101010101010101#64 = blockRow (b.zeroExtend 64) &&& 0x0101010101010101#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have h1 := ones_8 ⟨i, hi⟩
    have h2 := blockRow_8 b ⟨i, hi⟩
    simp only [BitVec.getLsbD_and] at *
    rw [h1, h2]
    by_cases h0 : i % 8 = 0
    · rw [hb _ (by omega), show 8 * (i / 8) = i by omega]
    · simp [h0]
  have : rowBlocks c = b.zeroExtend 64 := by
    show ((c3 &&& 0x0101010101010101#64) * 0x0102040810204080#64) >>> 56 = _
    rw [hm, gather_8]
  rw [this]
  simp only [BitVec.getLsbD_setWidth, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨_, h⟩
    have hk : k < 8 := BitVec.lt_of_getLsbD h
    rw [hb k hk, h3] at h
    obtain ⟨e, he, h⟩ := h
    exact ⟨hk, 8 * k + e, by omega, h⟩
  · rintro ⟨hk, i, hi, h⟩
    refine ⟨by omega, ?_⟩
    rw [hb k hk, h3]
    exact ⟨i - 8 * k, by omega, by rw [show 8 * k + (i - 8 * k) = i by omega]; exact h⟩

end MeasureProof
