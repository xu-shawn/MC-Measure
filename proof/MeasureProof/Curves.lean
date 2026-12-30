import MeasureProof.Terrain
import MeasureProof.Contest

/-! # The terrain over the ridges

tile.c has a list of curves for the splines over the ridges. Each is a polynomial between any two of the places in `at`, with coefficients in single
precision, and it knows where it turns around. Here the exact polynomials are found with `pieceOf`, and compared with that. -/

namespace MeasureProof

/-- `RULES.land.at` -/
def mark (i : Nat) : Rat := bin (Tables.places.getD i (0, 0))
/-- the most that the ridges can be, 1 and some room for rounding -/
def topRidge : Rat := 1 + 1 / 1048576
/-- piece `i` of the curves goes from `rim i` to `rim (i + 1)`, and its polynomial is in powers of the distance from `origin i` -/
def rim (i : Nat) : Rat := if i = 0 then -8 else if i ≤ 9 then mark (i - 1) else topRidge
def origin (i : Nat) : Rat := mark (i - 1)
/-- the same for cubiomes, where the ridges are at least -6 -/
def stretch (i : Nat) : Stretch := ⟨i == 0, mark 0, if i = 0 then -6 else rim i, rim (i + 1), origin i⟩

/-- `RULES.land.c` for 0, and `RULES.land.e[i]` for `i + 1` -/
def knotsOf (i : Nat) : List (Rat × Nat) := (Tables.knots.getD i []).map fun p => (bin p.1, p.2)

/-- which spline over the ridges belongs to which curve -/
def owners : List (Nat × Kid) :=
  ((knotsOf 0).zip (stack 0).2).flatMap fun p => match p.2.val with
    | .num v => (knotsOf (p.1.2 + 1)).map fun q => (q.2, .num v)
    | .sub i => ((knotsOf (p.1.2 + 1)).zip (stack i).2).map fun q => (q.1.2, q.2.val)

/-- the first one of a curve -/
def source (k : Nat) : Kid := ((owners.find? fun p => p.1 == k).map (·.2)).getD (.num 0)
def curveData (k : Nat) := Tables.curves.getD k (0, [], [])
/-- `deg`, and how many coefficients `curve_at` uses -/
def degree (k : Nat) : Nat := (curveData k).1
def terms (k : Nat) : Nat := if degree k > 3 then 7 else 4

/-- the polynomial of piece `i` -/
def rawPoly (s : Kid) (i : Nat) : List Rat := ((pieceOf (stretch i) 2 s).getD ([], ⟨0, 0⟩)).1
def poly' (k i : Nat) : List Rat := padd (rawPoly (source k) i) (List.replicate (terms k) 0)

/-- how many of the places are below `x`: `below` in tile.c. (There the places after the last are FAR, and nothing is over that) -/
def below (l : List Rat) (x : Rat) : Nat := (l.takeWhile fun p => decide (p < x)).length
def marks : List Rat := (List.range 9).map mark

/-- **A curve without rounding** -/
def curveX (k : Nat) (r : Rat) : Rat := let i := below marks r; pval (poly' k i) (r - origin i)

/-! ## What is checked about them -/

/-- the curve is one line without gaps -/
def joined (k : Nat) : Bool := (List.range 9).all fun i => decide (pval (poly' k i) (mark i - origin i) = pval (poly' k (i + 1)) 0)

/-- cubiomes' spline has the same polynomials, and rounding changes at most `e` -/
def owned (e : Rat) (p : Nat × Kid) : Bool := (List.range 10).all fun i => match pieceOf (stretch i) 2 p.2 with
  | some a => padd a.1 (List.replicate (terms p.1) 0) == poly' p.1 i && decide (a.2.e ≤ e)
  | none => false

/-- the places where it turns around, and what the C code has as its value there -/
def turnsOf (k : Nat) : List Rat := (curveData k).2.2.map fun p => bin p.1

/-- the ends of all pieces, the places where it turns around, and one more between any two of those -/
def cuts (k : Nat) : List Rat := halves ((List.range 10).flatMap fun i => rim i :: ((turnsOf k).filter fun t => decide (rim i < t) && decide (t < rim (i + 1))) ++ (if i = 9 then [topRidge] else []))
where halves : List Rat → List Rat
  | a :: b :: l => a :: (a + b) / 2 :: halves (b :: l)
  | l => l

/-- between two cuts the curve goes one way: if it goes up it gets back at most `s` times the way, and it is never steeper than `t` -/
def goes (s t : Rat) (k : Nat) (up : Bool) (l r : Rat) : Bool :=
  match (List.range 10).find? fun i => decide (rim i ≤ l) && decide (r ≤ rim (i + 1)) with
  | some i => steady (poly' k i) (origin i) (if up then -s else -t) (if up then t else s) l r
  | none => false

/-- the first list has the cuts, and the other the places where it turns around -/
def turning (s t : Rat) (k : Nat) : Bool → List Rat → List Rat → Bool
  | up, l :: r :: c, ts => goes s t k up l r && match ts with
    | x :: ts' => if r = x then turning s t k (!up) (r :: c) ts' else turning s t k up (r :: c) ts
    | [] => turning s t k up (r :: c) []
  | _, [l], [] => decide (l = topRidge)
  | _, _, _ => false

/-- one of the two ways for the first part -/
def bends (s t : Rat) (k : Nat) : Bool := turning s t k true (cuts k) (turnsOf k) || turning s t k false (cuts k) (turnsOf k)

/-! ## What that means -/

theorem below_eq {x : Rat} : ∀ {l : List Rat} {i : Nat}, i ≤ l.length → (∀ j < i, l.getD j 0 < x) → (i < l.length → x ≤ l.getD i 0) → below l x = i
  | [], i, h, _, _ => by have : i = 0 := by simpa using h
                         subst this; rfl
  | a :: l, 0, _, _, h => by
    have h := h (by simp); have : ¬ a < x := by have h : x ≤ a := by simpa using h
                                                grind
    unfold below; rw [List.takeWhile_cons]; simp [this]
  | a :: l, i + 1, h, h1, h2 => by
    have a1 : a < x := by simpa using h1 0 (by omega)
    have := below_eq (x := x) (l := l) (i := i) (by simpa using h) (fun j hj => by simpa using h1 (j + 1) (by omega)) (fun hi => by simpa using h2 (by simpa using hi))
    unfold below at *; rw [List.takeWhile_cons]; simp [a1, this]

theorem below_lt {x : Rat} : ∀ {l : List Rat} {j : Nat}, j < below l x → l.getD j 0 < x
  | [], j, h => by simp [below] at h
  | a :: l, j, h => by
    unfold below at h; rw [List.takeWhile_cons] at h
    by_cases a1 : a < x
    · simp only [a1, decide_true, ite_true, List.length_cons] at h
      cases j with
      | zero => simpa using a1
      | succ j => simpa using below_lt (l := l) (j := j) (by unfold below; omega)
    · simp [a1] at h
theorem below_le (l : List Rat) (x : Rat) : below l x ≤ l.length := by
  induction l with
  | nil => simp [below]
  | cons a l ih => unfold below at *; rw [List.takeWhile_cons]; split <;> simp <;> omega
theorem below_ge {x : Rat} : ∀ {l : List Rat}, below l x < l.length → x ≤ l.getD (below l x) 0
  | [], h => by simp [below] at h
  | a :: l, h => by
    unfold below at *; rw [List.takeWhile_cons] at *
    by_cases a1 : a < x
    · simp only [a1, decide_true, ite_true, List.length_cons] at h ⊢
      have := below_ge (l := l) (x := x) (by unfold below; omega)
      unfold below at this; simpa using this
    · simp [a1]; grind

theorem marks_up : ∀ i < 9, ∀ j < i, mark j < mark i := by decide +kernel
theorem marks_get {i : Nat} (h : i < 9) : marks.getD i 0 = mark i := by unfold marks; simp [List.getD, h]
theorem marks_ends : -8 < mark 0 ∧ mark 8 < topRidge := by decide +kernel

theorem mark_mono {i j : Nat} (h : i ≤ j) (hj : j < 9) : mark i ≤ mark j := by
  rcases Nat.lt_or_ge i j with h1 | h1
  · exact Rat.le_of_lt (marks_up j hj i h1)
  · rw [show i = j by omega]; exact Rat.le_refl

theorem rim_succ {i : Nat} (h : i < 9) : rim (i + 1) = mark i := by unfold rim; rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel]
theorem rim_ten : rim 10 = topRidge := rfl

/-- **On all of piece `i` it is that polynomial**, at both ends too -/
theorem curveX_piece {k : Nat} (hj : joined k = true) {i : Nat} (hi : i < 10) {r : Rat} (h0 : rim i ≤ r) (h1 : r ≤ rim (i + 1)) : curveX k r = pval (poly' k i) (r - origin i) := by
  have len : marks.length = 9 := by unfold marks; simp
  have inside : ∀ i < 10, (i ≠ 0 → mark (i - 1) < r) → r ≤ rim (i + 1) → below marks r = i := by
    intro i hi h0 h1
    refine below_eq (by omega) (fun j hj => ?_) (fun hl => ?_)
    · rw [marks_get (by omega)]
      have := h0 (by omega); have := mark_mono (show j ≤ i - 1 by omega) (by omega); grind
    · rw [marks_get (by omega), ← rim_succ (by omega)]; exact h1
  unfold curveX
  dsimp only
  by_cases h : i ≠ 0 → mark (i - 1) < r
  · rw [inside i hi h h1]
  · -- it is the place between two pieces
    have i0 : i ≠ 0 := fun e => h (fun n => absurd e n)
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [rim_succ (by omega)] at h0
    have e : r = mark j := by
      have : ¬ mark j < r := fun hh => h fun _ => hh
      grind
    rw [inside j (by omega) (fun n => by
      have := marks_up j (by omega) (j - 1) (by omega); rw [e]; exact this) (by rw [rim_succ (by omega), e]; exact Rat.le_refl)]
    unfold joined at hj
    rw [List.all_eq_true] at hj
    have := of_decide_eq_true (hj j (List.mem_range.2 (by omega)))
    rw [e, this]; congr 1; unfold origin; rw [Nat.add_sub_cancel]; grind

theorem terms_pad (p : List Rat) (n : Nat) (x : Rat) : pval (padd p (List.replicate n 0)) x = pval p x := by
  rw [pval_add, pval_zero (p := List.replicate n 0) (by rw [List.all_eq_true]; intro y hy; rw [(List.mem_replicate.1 hy).2]; rfl)]; grind

/-- **What cubiomes gets for a spline over the ridges is near its curve** -/
theorem owned_spec {e : Rat} {p : Nat × Kid} (h : owned e p = true) (hj : joined p.1 = true) {vals : Nat → Rat} (h0 : -6 ≤ vals 2) (h1 : vals 2 < topRidge) {v : Rat}
    (hv : getSpline all vals 2 p.2 v) : ab (v - curveX p.1 (vals 2)) ≤ e := by
  unfold owned at h
  rw [List.all_eq_true] at h
  have key : ∀ i < 10, (stretch i).In (vals 2) → rim i ≤ vals 2 → ab (v - curveX p.1 (vals 2)) ≤ e := by
    intro i hi hr h2
    have h := h i (List.mem_range.2 hi)
    split at h
    · rename_i a ha
      rw [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      have := (pieceOf_spec hr 2 _ _ ha v hv).off
      rw [curveX_piece hj hi h2 hr.2.1, ← h.1, terms_pad]; exact Rat.le_trans this h.2
    · cases h
  have M := mark_mono (i := 0) (j := 8)
  by_cases a : vals 2 ≤ mark 0
  · exact key 0 (by omega) ⟨h0, a, a⟩ (by show (-8 : Rat) ≤ _; grind)
  have a : mark 0 < vals 2 := by grind
  -- the last piece that starts at or before it
  have : ∀ n < 9, (∃ i < n, mark i ≤ vals 2 ∧ vals 2 < mark (i + 1)) ∨ mark n ≤ vals 2 := by
    intro n
    induction n with
    | zero => intro _; exact Or.inr (Rat.le_of_lt a)
    | succ n ih =>
      intro hn
      rcases ih (by omega) with ⟨i, h1, h2⟩ | h
      · exact Or.inl ⟨i, by omega, h2⟩
      · rcases (by grind : vals 2 < mark (n + 1) ∨ mark (n + 1) ≤ vals 2) with h3 | h3
        · exact Or.inl ⟨n, by omega, h, h3⟩
        · exact Or.inr h3
  have goal : ∀ i < 9, mark i ≤ vals 2 → vals 2 < rim (i + 1 + 1) → ab (v - curveX p.1 (vals 2)) ≤ e := by
    intro i hi h2 h3
    refine key (i + 1) (by omega) ⟨?_, Rat.le_of_lt h3, ?_⟩ (by rw [rim_succ hi]; exact h2)
    · show (if i + 1 = 0 then (-6 : Rat) else rim (i + 1)) ≤ _
      rw [ite_eq_right (by omega), rim_succ hi]; exact h2
    · show if (i + 1 == 0) = true then _ else _
      rw [ite_eq_right (by simp)]; exact ⟨a, h3⟩
  rcases this 8 (by omega) with ⟨i, hi, h2, h3⟩ | h
  · exact goal i (by omega) h2 (by rw [rim_succ (by omega)]; exact h3)
  · exact goal 8 (by omega) h (by rw [rim_ten]; exact h1)

/-! ## Where a curve goes -/

/-- a number between two others has a value that is not further than `d` outside of theirs -/
def Goes (f : Rat → Rat) (d l r : Rat) : Prop := ∀ x y z, l ≤ x → x ≤ y → y ≤ z → z ≤ r → (f x - d ≤ f y ∨ f z - d ≤ f y) ∧ (f y ≤ f x + d ∨ f y ≤ f z + d)

/-- the same between any two of the places in the list, and before and after them -/
def Wave (f : Rat → Rat) (d : Rat) : List Rat → Rat → Rat → Prop
  | [], l, r => Goes f d l r
  | t :: ts, l, r => Goes f d l t ∧ Wave f d ts t r

/-- an end of a range or one of the places in it: where `curve_range` looks -/
def Stop (ts : List Rat) (lo hi p : Rat) : Prop := p = lo ∨ p = hi ∨ (p ∈ ts ∧ lo < p ∧ p < hi)

/-- **The lowest and the highest value in a range are at its ends, or where the curve turns around** -/
theorem Wave.stops {f : Rat → Rat} {d : Rat} : ∀ {ts : List Rat} {l r : Rat}, Wave f d ts l r → ∀ {lo y hi : Rat}, l ≤ lo → lo ≤ y → y ≤ hi → hi ≤ r →
    (∃ p, Stop ts lo hi p ∧ f p - d ≤ f y) ∧ ∃ p, Stop ts lo hi p ∧ f y ≤ f p + d
  | [], l, r, h, lo, y, hi, h0, h1, h2, h3 => by
    have ⟨a, b⟩ := h lo y hi h0 h1 h2 h3
    exact ⟨a.elim (fun a => ⟨lo, Or.inl rfl, a⟩) (fun a => ⟨hi, Or.inr (Or.inl rfl), a⟩), b.elim (fun a => ⟨lo, Or.inl rfl, a⟩) (fun a => ⟨hi, Or.inr (Or.inl rfl), a⟩)⟩
  | t :: ts, l, r, ⟨h, k⟩, lo, y, hi, h0, h1, h2, h3 => by
    have more : ∀ {lo p}, lo ≤ p → t ≤ p → Stop ts p hi = Stop ts p hi := fun _ _ => rfl
    by_cases c : hi ≤ t
    · have ⟨a, b⟩ := h lo y hi h0 h1 h2 c
      exact ⟨a.elim (fun a => ⟨lo, Or.inl rfl, a⟩) (fun a => ⟨hi, Or.inr (Or.inl rfl), a⟩), b.elim (fun a => ⟨lo, Or.inl rfl, a⟩) (fun a => ⟨hi, Or.inr (Or.inl rfl), a⟩)⟩
    by_cases e : t ≤ lo
    · have ⟨⟨p, p1, p2⟩, ⟨q, q1, q2⟩⟩ := Wave.stops k e h1 h2 h3
      have w : ∀ {p}, Stop ts lo hi p → Stop (t :: ts) lo hi p := fun s => s.elim Or.inl fun s => Or.inr (s.elim Or.inl fun s => Or.inr ⟨List.mem_cons_of_mem _ s.1, s.2⟩)
      exact ⟨⟨p, w p1, p2⟩, ⟨q, w q1, q2⟩⟩
    have ht : Stop (t :: ts) lo hi t := Or.inr (Or.inr ⟨List.mem_cons_self, by grind, by grind⟩)
    by_cases g : y ≤ t
    · have ⟨a, b⟩ := h lo y t h0 h1 g Rat.le_refl
      exact ⟨a.elim (fun a => ⟨lo, Or.inl rfl, a⟩) (fun a => ⟨t, ht, a⟩), b.elim (fun a => ⟨lo, Or.inl rfl, a⟩) (fun a => ⟨t, ht, a⟩)⟩
    · have ⟨⟨p, p1, p2⟩, ⟨q, q1, q2⟩⟩ := Wave.stops k (lo := t) (y := y) (hi := hi) Rat.le_refl (by grind) h2 h3
      have w : ∀ {p}, Stop ts t hi p → Stop (t :: ts) lo hi p := fun s => s.elim (fun s => s ▸ ht) fun s => Or.inr (s.elim Or.inl fun s => Or.inr ⟨List.mem_cons_of_mem _ s.1, by grind, s.2.2⟩)
      exact ⟨⟨p, w p1, p2⟩, ⟨q, w q1, q2⟩⟩

section
variable {s t : Rat} {k : Nat}

def lower (s t : Rat) (up : Bool) : Rat := if up then -s else -t
def upper (s t : Rat) (up : Bool) : Rat := if up then t else s

theorem goes_spec (hj : joined k = true) {up : Bool} {l r : Rat} (h : goes s t k up l r = true) : Climbs (curveX k) (lower s t up) (upper s t up) l r := by
  unfold goes at h
  split at h
  · rename_i i hi
    have h1 := List.find?_some hi
    have h2 := List.mem_range.1 (List.mem_of_find?_eq_some hi)
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h1
    have := steady_spec h
    intro x y a b c
    rw [curveX_piece hj h2 (Rat.le_trans h1.1 a) (Rat.le_trans (Rat.le_trans b c) h1.2), curveX_piece hj h2 (Rat.le_trans h1.1 (Rat.le_trans a b)) (Rat.le_trans c h1.2)]
    exact this x y a b c
  · cases h

theorem goes_lt {up : Bool} {l r : Rat} (h : goes s t k up l r = true) : l < r := by
  unfold goes at h
  split at h
  · unfold steady at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.2
  · cases h

theorem turning_top : ∀ {c : List Rat} {ts : List Rat} {up : Bool} {l : Rat}, turning s t k up (l :: c) ts = true → l ≤ topRidge
  | [], ts, up, l, h => by
    cases ts with
    | nil => have : l = topRidge := of_decide_eq_true (by cases up <;> exact h)
             rw [this]; exact Rat.le_refl
    | cons => cases up <;> cases h
  | r :: c, ts, up, l, h => by
    have h' : (goes s t k up l r && match ts with
      | x :: ts' => if r = x then turning s t k (!up) (r :: c) ts' else turning s t k up (r :: c) ts
      | [] => turning s t k up (r :: c) []) = true := by
      cases ts <;> cases up <;> exact h
    rw [Bool.and_eq_true] at h'
    refine Rat.le_trans (Rat.le_of_lt (goes_lt h'.1)) ?_
    have h2 := h'.2
    cases ts with
    | nil => exact turning_top h2
    | cons x ts => dsimp only at h2; split at h2 <;> exact turning_top h2

theorem climbs_goes {f : Rat → Rat} (hs : 0 ≤ s) {up : Bool} {l r : Rat} (h : Climbs f (lower s t up) (upper s t up) l r) (h8 : -8 ≤ l) (h1 : r ≤ 2) : Goes f (10 * s) l r := by
  intro x y z a b c e
  have h2 := h x y a b (Rat.le_trans c e); have h3 := h y z (Rat.le_trans a b) c e
  have w1 := Rat.mul_le_mul_of_nonneg_left (show y - x ≤ 10 by grind) hs; have w2 := Rat.mul_le_mul_of_nonneg_left (show z - y ≤ 10 by grind) hs
  unfold lower upper at *
  cases up <;> simp only [Bool.false_eq_true, ite_true, ite_false] at h2 h3
  · exact ⟨Or.inr (by grind), Or.inl (by grind)⟩
  · exact ⟨Or.inl (by grind), Or.inr (by grind)⟩

theorem turning_spec (hj : joined k = true) (hs : 0 ≤ s) (hst : s ≤ t) : ∀ {c : List Rat} {ts : List Rat} {up : Bool} {l a : Rat}, turning s t k up (l :: c) ts = true →
    -8 ≤ a → a ≤ l → Climbs (curveX k) (lower s t up) (upper s t up) a l → Wave (curveX k) (10 * s) ts a topRidge ∧ Climbs (curveX k) (-t) t a topRidge
  | [], ts, up, l, a, h, h8, hal, hc => by
    have wide : Climbs (curveX k) (-t) t a l := hc.weak (by unfold lower; split <;> grind) (by unfold upper; split <;> grind)
    cases ts with
    | nil =>
      have : l = topRidge := of_decide_eq_true (by cases up <;> exact h)
      rw [this] at hc wide
      exact ⟨climbs_goes hs hc h8 (by decide +kernel), wide⟩
    | cons => cases up <;> cases h
  | r :: c, ts, up, l, a, h, h8, hal, hc => by
    have h' : (goes s t k up l r && match ts with
      | x :: ts' => if r = x then turning s t k (!up) (r :: c) ts' else turning s t k up (r :: c) ts
      | [] => turning s t k up (r :: c) []) = true := by
      cases ts <;> cases up <;> exact h
    rw [Bool.and_eq_true] at h'
    obtain ⟨h1, h2⟩ := h'
    have lr := goes_lt h1
    have hr := hc.join (goes_spec hj h1)
    have here : ∀ up, Climbs (curveX k) (lower s t up) (upper s t up) r r := by
      intro up x y a b c; have : x = y := by grind
      subst this; rw [show x - x = 0 by grind, show ∀ z : Rat, z - z = 0 from fun z => by grind]; constructor <;> grind
    have wide : Climbs (curveX k) (-t) t a r := hr.weak (by unfold lower; split <;> grind) (by unfold upper; split <;> grind)
    cases ts with
    | nil => exact turning_spec hj hs hst h2 h8 (by grind) hr
    | cons x ts =>
      dsimp only at h2
      split at h2
      · rename_i e
        have ⟨p, q⟩ := turning_spec hj hs hst h2 (by grind) Rat.le_refl (here _)
        subst e
        have top : r ≤ topRidge := turning_top h2
        exact ⟨⟨climbs_goes hs hr h8 (Rat.le_trans top (by decide +kernel)), p⟩, wide.join q⟩
      · exact turning_spec hj hs hst h2 h8 (by grind) hr

theorem cuts_start (k : Nat) : ∃ c, cuts k = -8 :: c := by
  have : ∀ a l, ∃ c, cuts.halves (a :: l) = a :: c := by intro a l; cases l <;> exact ⟨_, rfl⟩
  have e : (List.range 10) = 0 :: (List.range 10).tail := by decide
  unfold cuts; rw [e, List.flatMap_cons]
  exact this _ _

/-- **A curve goes up or down between the places where it turns around, and it is never steeper than `t`** -/
theorem bends_spec (hj : joined k = true) (hs : 0 ≤ s) (hst : s ≤ t) (h : bends s t k = true) :
    Wave (curveX k) (10 * s) (turnsOf k) (-8) topRidge ∧ Climbs (curveX k) (-t) t (-8) topRidge := by
  obtain ⟨c, e⟩ := cuts_start k
  unfold bends at h
  rw [Bool.or_eq_true, e] at h
  have here : ∀ up, Climbs (curveX k) (lower s t up) (upper s t up) (-8) (-8) := by
    intro up x y a b c; have : x = y := by grind
    subst this; rw [show x - x = 0 by grind, show ∀ z : Rat, z - z = 0 from fun z => by grind]; constructor <;> grind
  rcases h with h | h <;> exact turning_spec hj hs hst h Rat.le_refl Rat.le_refl (here _)
end

/-! ## The numbers in the C code -/

section
variable {m : Type → Type} [Monad m] (A : Arith m)

/-- a polynomial from its highest coefficient on: with four of them it is `((d * c[3] + c[2]) * d + c[1]) * d + c[0]` -/
def horner (d : Rat) : List Rat → m Rat
  | [] => return 0
  | [c] => return c
  | c :: l => do A.add (← A.mul (← horner d l) d) c
end

/-- how far that is off, for exact coefficients `p` and numbers up to `w` that are off by `e` -/
def hornerEst (w e : Rat) : List Rat → List Rat → Est
  | c :: c' :: l, p :: p' :: l' => ((((hornerEst w e (c' :: l) (p' :: l')).mul ⟨w, e⟩).round).plus ⟨ab p, ab (c - p)⟩).round
  | [c], [p] => ⟨ab p, ab (c - p)⟩
  | _, _ => ⟨0, 0⟩
def hornerFits (w e : Rat) : List Rat → List Rat → Bool
  | c :: c' :: l, p :: p' :: l' => hornerFits w e (c' :: l) (p' :: l') && ((hornerEst w e (c' :: l) (p' :: l')).mul ⟨w, e⟩).fits &&
    (((((hornerEst w e (c' :: l) (p' :: l')).mul ⟨w, e⟩).round).plus ⟨ab p, ab (c - p)⟩)).fits
  | [_], [_] => true
  | _, _ => false

theorem horner_off {w e d D : Rat} (hd : (Est.mk w e).Of d D) : ∀ (c p : List Rat), hornerFits w e c p = true → ∀ v, horner all d c v → (hornerEst w e c p).Of v (pval p D)
  | [c], [p], _, v, hv => by
    rw [show v = c from hv, pval_one]; exact ⟨Rat.le_refl, Rat.le_refl⟩
  | c :: c' :: l, p :: p' :: l', h, v, hv => by
    unfold hornerFits at h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h
    obtain ⟨x, hx, y, hy, hv⟩ := hv
    have := ((((horner_off hd (c' :: l) (p' :: l') h.1.1 x hx).mul hd).wide hy (fit_le h.1.2)).plus (⟨Rat.le_refl, Rat.le_refl⟩ : (Est.mk (ab p) (ab (c - p))).Of c p)).wide (Or.inr hv.1) (fit_le h.2)
    rwa [show pval (p :: p' :: l') D = pval (p' :: l') D * D + p by show p + D * _ = _; grind]
  | [], _, h, _, _ => by cases h
  | [_], [], h, _, _ => by cases h
  | [_], _ :: _ :: _, h, _, _ => by cases h
  | _ :: _ :: _, [], h, _, _ => by cases h
  | _ :: _ :: _, [_], h, _, _ => by cases h

/-- `c[i]`, those that `curve_at` uses -/
def coefs (k i : Nat) : List Rat := (((curveData k).2.1.getD i []).map bin).take (terms k)

section
variable {m : Type → Type} [Monad m] (A : Arith m)

/-- one piece in `curve_at` -/
def curvePiece (k : Nat) (r : Rat) (i : Nat) : m Rat := do horner A (← A.sub r (origin i)) (coefs k i)

/-- `curve_at`, for the pieces from `i` to `i + n` -/
def curveAt (k : Nat) (r : Rat) (i : Nat) : Nat → m Rat
  | 0 => curvePiece A k r i
  | n + 1 => do
    let y ← curveAt k r i n
    let q ← curvePiece A k r (i + n + 1)
    return if r > mark (i + n) then q else y

/-- the limits that all lanes of a vector have together: the numbers in `Place` after `r` -/
structure Limits where
  c0 : Rat
  c1 : Rat
  e0 : Rat
  e1 : Rat
  r0 : Rat
  r1 : Rat
  lo0 : Nat
  lo1 : Nat
  hi0 : Nat
  hi1 : Nat

/-- `curve_range`. The C code also keeps the result for the next time -/
def curveRange (o : Limits) (r : Span) (k : Nat) : m Span := do
  let a ← curveAt A k r.lo o.lo0 (o.lo1 - o.lo0)
  let b ← curveAt A k r.hi o.hi0 (o.hi1 - o.hi0)
  return (curveData k).2.2.foldl (fun y t => if bin t.1 ≤ o.r0 ∨ bin t.1 ≥ o.r1 then y else
    if r.lo < bin t.1 ∧ r.hi > bin t.1 then ⟨vmin y.lo (bin t.2), vmax y.hi (bin t.2)⟩ else y) ⟨vmin a b, vmax a b⟩
end

/-- what the limits have to be for a lane -/
structure Limits.Ok (o : Limits) (c e r : Span) : Prop where
  c0 : o.c0 ≤ c.lo
  c1 : c.hi ≤ o.c1
  e0 : o.e0 ≤ e.lo
  e1 : e.hi ≤ o.e1
  r0 : o.r0 ≤ r.lo
  r1 : r.hi ≤ o.r1
  lo0 : o.lo0 ≤ below marks r.lo
  lo1 : below marks r.lo ≤ o.lo1
  hi0 : o.hi0 ≤ below marks r.hi
  hi1 : below marks r.hi ≤ o.hi1
  most : o.lo1 ≤ 9 ∧ o.hi1 ≤ 9

theorem curveAt_piece {k : Nat} {r : Rat} {i : Nat} (hi : i ≤ below marks r) : ∀ (n : Nat), i + n ≤ 9 → ∀ y, curveAt all k r i n y →
    curvePiece all k r (min (i + n) (below marks r)) y
  | 0, _, y, h => by rwa [Nat.add_zero, Nat.min_eq_left hi]
  | n + 1, hn, y, ⟨a, ha, q, hq, hy⟩ => by
    have IH := curveAt_piece hi n (by omega) a ha
    have len : marks.length = 9 := by unfold marks; simp
    subst hy
    show curvePiece all k r (min (i + n + 1) (below marks r)) _
    by_cases c : i + n + 1 ≤ below marks r
    · have := below_lt (l := marks) (x := r) (j := i + n) (by omega)
      rw [marks_get (by omega)] at this
      rw [ite_eq_left this, Nat.min_eq_left c]; exact hq
    · have : ¬ r > mark (i + n) := by
        have h1 := below_ge (l := marks) (x := r) (by omega)
        rw [marks_get (by omega)] at h1
        have := mark_mono (show below marks r ≤ i + n by omega) (by omega); grind
      rw [ite_eq_right this, Nat.min_eq_right (by omega)]; rwa [Nat.min_eq_right (by omega)] at IH

def width (i : Nat) : Rat := rim (i + 1) - rim i
/-- the coefficients and the values at the places where it turns around are off by at most `e`, and no number that comes out is over `M` -/
def coded (e M : Rat) (k : Nat) : Bool :=
  ((List.range 10).all fun i =>
    let s := hornerEst (width i) (u * width i + speck) (coefs k i) (poly' k i)
    hornerFits (width i) (u * width i + speck) (coefs k i) (poly' k i) && decide (s.e ≤ e) && decide (s.m + s.e ≤ M)) &&
  (curveData k).2.2.all fun t => decide (ab (bin t.2 - curveX k (bin t.1)) ≤ e) && decide (ab (bin t.2) ≤ M)

/-- all that is checked for curve `k` -/
def curveOk (s t e M : Rat) (k : Nat) : Bool := joined k && bends s t k && coded e M k

theorem vmin_1 (a b : Rat) : vmin a b ≤ a := by unfold vmin; split <;> grind
theorem vmin_2 (a b : Rat) : vmin a b ≤ b := by unfold vmin; split <;> grind
theorem vmax_1 (a b : Rat) : a ≤ vmax a b := by unfold vmax; split <;> grind
theorem vmax_2 (a b : Rat) : b ≤ vmax a b := by unfold vmax; split <;> grind
theorem vmin_most {a b M : Rat} (ha : ab a ≤ M) (hb : ab b ≤ M) : ab (vmin a b) ≤ M := by unfold vmin; split <;> assumption
theorem vmax_most {a b M : Rat} (ha : ab a ≤ M) (hb : ab b ≤ M) : ab (vmax a b) ≤ M := by unfold vmax; split <;> assumption

/-- both ends of a range are at most `M` -/
def Span.In (s : Span) (M : Rat) : Prop := ab s.lo ≤ M ∧ ab s.hi ≤ M

variable {s t e M : Rat} {k : Nat}

theorem piece_of {r : Rat} (h0 : -8 ≤ r) (h1 : r ≤ topRidge) : below marks r < 10 ∧ rim (below marks r) ≤ r ∧ r ≤ rim (below marks r + 1) := by
  have len : marks.length = 9 := by unfold marks; simp
  have l9 := below_le marks r
  refine ⟨by omega, ?_, ?_⟩
  · by_cases h : below marks r = 0
    · rw [h]; exact h0
    · have := below_lt (l := marks) (x := r) (j := below marks r - 1) (by omega)
      rw [marks_get (by omega)] at this
      have e := rim_succ (i := below marks r - 1) (by omega)
      rw [show below marks r - 1 + 1 = below marks r by omega] at e; rw [e]; exact Rat.le_of_lt this
  · by_cases h : below marks r = 9
    · rw [h]; exact h1
    · have := below_ge (l := marks) (x := r) (by omega)
      rw [marks_get (by omega)] at this
      rw [rim_succ (by omega)]; exact this

theorem curveAt_off (h : curveOk s t e M k = true) {r : Rat} (h0 : -8 ≤ r) (h1 : r ≤ topRidge) {i j : Nat} (hi : i ≤ below marks r) (hj : below marks r ≤ j) (h9 : j ≤ 9)
    {y : Rat} (hy : curveAt all k r i (j - i) y) : ab (y - curveX k r) ≤ e ∧ ab y ≤ M := by
  have := curveAt_piece hi (j - i) (by omega) y hy
  rw [Nat.add_sub_cancel' (by omega), Nat.min_eq_right hj] at this
  obtain ⟨p1, p2, p3⟩ := piece_of h0 h1
  generalize below marks r = n at *
  unfold curveOk coded at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true] at h
  have hc := h.2.1 n (List.mem_range.2 p1)
  dsimp only at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨d, hd, hy⟩ := this
  have wide : ab (r - origin n) ≤ width n := by
    unfold width
    by_cases h : n = 0
    · subst h
      have : origin 0 = rim 1 := by unfold origin; rw [rim_succ (by omega)]
      rw [ab_le]; have e0 : rim 0 = -8 := rfl; rw [this, e0] at *
      have : rim (0 + 1) = rim 1 := rfl
      constructor <;> grind
    · have : origin n = rim n := by
        unfold origin; have := rim_succ (i := n - 1) (by omega); rw [show n - 1 + 1 = n by omega] at this; exact this.symm
      rw [this, ab_le]; constructor <;> grind
  have w2 : width n ≤ 4294967296 := by
    have : ∀ n < 10, width n ≤ 4294967296 := by decide +kernel
    exact this n p1
  have near : (Est.mk (width n) (u * width n + speck)).Of d (r - origin n) := by
    refine ⟨wide, ?_⟩
    have := near_of_exact (Or.inr hd) (Rat.le_trans wide w2); have := Rat.mul_le_mul_of_nonneg_left wide (Rat.le_of_lt u_pos); grind
  have := horner_off near _ _ hc.1.1 y hy
  rw [curveX_piece h.1.1 p1 p2 p3]
  exact ⟨Rat.le_trans this.off hc.1.2, Rat.le_trans this.abs hc.2⟩

/-- one step of the loop over the places where a curve turns around -/
def turnStep (o : Limits) (r y : Span) (t : (Int × Nat) × (Int × Nat)) : Span :=
  if bin t.1 ≤ o.r0 ∨ bin t.1 ≥ o.r1 then y else if r.lo < bin t.1 ∧ r.hi > bin t.1 then ⟨vmin y.lo (bin t.2), vmax y.hi (bin t.2)⟩ else y

theorem turnStep_all {o : Limits} {r : Span} (h0 : o.r0 ≤ r.lo) (h1 : r.hi ≤ o.r1) : ∀ (l : List ((Int × Nat) × (Int × Nat))), (∀ t ∈ l, ab (bin t.2) ≤ M) → ∀ y : Span, y.In M →
    (l.foldl (turnStep o r) y).lo ≤ y.lo ∧ y.hi ≤ (l.foldl (turnStep o r) y).hi ∧ (l.foldl (turnStep o r) y).In M ∧
    ∀ t ∈ l, r.lo < bin t.1 → bin t.1 < r.hi → (l.foldl (turnStep o r) y).lo ≤ bin t.2 ∧ bin t.2 ≤ (l.foldl (turnStep o r) y).hi
  | [], _, y, hy => ⟨Rat.le_refl, Rat.le_refl, hy, fun _ h => by cases h⟩
  | t :: l, hl, y, hy => by
    rw [List.foldl_cons]
    have t1 := hl t List.mem_cons_self
    have one : (turnStep o r y t).lo ≤ y.lo ∧ y.hi ≤ (turnStep o r y t).hi ∧ (turnStep o r y t).In M ∧
        (r.lo < bin t.1 → bin t.1 < r.hi → (turnStep o r y t).lo ≤ bin t.2 ∧ bin t.2 ≤ (turnStep o r y t).hi) := by
      unfold turnStep
      split
      · exact ⟨Rat.le_refl, Rat.le_refl, hy, fun a b => by grind⟩
      · split
        · exact ⟨vmin_1 _ _, vmax_1 _ _, ⟨vmin_most hy.1 t1, vmax_most hy.2 t1⟩, fun _ _ => ⟨vmin_2 _ _, vmax_2 _ _⟩⟩
        · exact ⟨Rat.le_refl, Rat.le_refl, hy, fun a b => by grind⟩
    obtain ⟨a1, a2, a3, a4⟩ := one
    obtain ⟨b1, b2, b3, b4⟩ := turnStep_all h0 h1 l (fun t h => hl t (List.mem_cons_of_mem _ h)) _ a3
    refine ⟨Rat.le_trans b1 a1, Rat.le_trans a2 b2, b3, fun x hx c1 c2 => ?_⟩
    rcases List.mem_cons.1 hx with e | e
    · subst e; have := a4 c1 c2; exact ⟨Rat.le_trans b1 this.1, Rat.le_trans this.2 b2⟩
    · exact b4 x e c1 c2

/-- **The range that `curve_range` finds for a curve**, and how far the curve can be outside of it -/
theorem curveRange_spec (h : curveOk s t e M k = true) (hs : 0 ≤ s) (hst : s ≤ t) {o : Limits} {c x r y : Span} (ho : o.Ok c x r) (h0 : -8 ≤ r.lo) (h1 : r.hi ≤ topRidge) (h01 : r.lo ≤ r.hi)
    (hy : curveRange all o r k y) : (∀ R, r.has R → y.lo - (e + 10 * s) ≤ curveX k R ∧ curveX k R ≤ y.hi + (e + 10 * s)) ∧ y.In M := by
  obtain ⟨a, ha, b, hb, hy⟩ := hy
  have hy : y = (curveData k).2.2.foldl (turnStep o r) ⟨vmin a b, vmax a b⟩ := hy
  have A := curveAt_off h h0 (by grind) ho.lo0 ho.lo1 ho.most.1 ha
  have B := curveAt_off h (by grind) h1 ho.hi0 ho.hi1 ho.most.2 hb
  have hc := h
  unfold curveOk coded at hc
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hc
  have T := hc.2.2
  rw [List.all_eq_true] at T
  simp only [Bool.and_eq_true, decide_eq_true_eq] at T
  have F := turnStep_all ho.r0 ho.r1 (curveData k).2.2 (fun t ht => (T t ht).2) ⟨vmin a b, vmax a b⟩ ⟨vmin_most A.2 B.2, vmax_most A.2 B.2⟩
  rw [← hy] at F
  dsimp only at F
  obtain ⟨F1, F2, F3, F4⟩ := F
  refine ⟨fun R hR => ?_, F3⟩
  have at_stop : ∀ p, Stop (turnsOf k) r.lo r.hi p → y.lo - e ≤ curveX k p ∧ curveX k p ≤ y.hi + e := by
    intro p hp
    rcases hp with rfl | rfl | ⟨hp, p1, p2⟩
    · have := ab_le.1 A.1; have := vmin_1 a b; have := vmax_1 a b; constructor <;> grind
    · have := ab_le.1 B.1; have := vmin_2 a b; have := vmax_2 a b; constructor <;> grind
    · unfold turnsOf at hp
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp
      have := ab_le.1 (T t ht).1; have := F4 t ht p1 p2; constructor <;> grind
  obtain ⟨⟨p, p1, p2⟩, ⟨q, q1, q2⟩⟩ := (bends_spec hc.1.1 hs hst hc.1.2).1.stops h0 hR.1 hR.2 h1
  have := at_stop p p1; have := at_stop q q1
  constructor <;> grind

/-- a curve is never steeper than `t` -/
theorem curveX_move (h : curveOk s t e M k = true) (hs : 0 ≤ s) (hst : s ≤ t) {x y : Rat} (hx : -8 ≤ x ∧ x ≤ topRidge) (hy : -8 ≤ y ∧ y ≤ topRidge) : ab (curveX k y - curveX k x) ≤ t * ab (y - x) := by
  unfold curveOk at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  have c := (bends_spec h.1.1 hs hst h.1.2).2
  rcases Rat.le_total (a := x) (b := y) with g | g
  · have := c x y hx.1 g hy.2; rw [ab_of_nonneg (show 0 ≤ y - x by grind), ab_le]; constructor <;> grind
  · have := c y x hy.1 g hx.2; rw [ab_sub_comm y x, ab_of_nonneg (show 0 ≤ x - y by grind), ab_le]; constructor <;> grind


end MeasureProof
