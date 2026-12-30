import MeasureProof.Search
import MeasureProof.Table

/-! # The biome of a climate, as fast.c looks it up

`closest` in fast.c takes the surface biome from a table by the bands that the climate values are in, and compares its
distance with the ones of the few cave biomes. `closest_eq` says that this always gives what cubiomes finds in its tree. -/

namespace MeasureProof

/-- how many of the edges are not over `v`: `band[a]` in `closest` -/
def bandIn (e : List Int) (v : Int) : Nat := e.countP (· ≤ v)

/-- `o * o` in `closest`: the square of the distance to a range -/
def far (v lo hi : Int) : Int :=
  let o := if v < lo then lo - v else if v ≥ hi then v - hi + 1 else 0
  o * o

/-- the sum for the surface, `k` = -1 -/
def surfaceDist (np : NP) : Int :=
  let d := np (place D)
  let s := if d < 5000 then 0 else 10000
  far (np (place T)) (ends T).1 (ends T).2 + far (np (place H)) (ends H).1 (ends H).2 + far (np (place C)) (ends C).1 (ends C).2 +
    far (np (place E)) (ends E).1 (ends E).2 + far (np (place W)) (ends W).1 (ends W).2 + far d s s

/-- the sum for a cave -/
def Cave.dist (c : Cave) (np : NP) : Int :=
  far (np (place T)) (c.lo T) (c.hi T) + far (np (place H)) (c.lo H) (c.hi H) + far (np (place C)) (c.lo C) (c.hi C) +
    far (np (place E)) (c.lo E) (c.hi E) + far (np (place W)) (c.lo W) (c.hi W) + far (np (place D)) (c.lo D) (c.hi D)

/-- the biome from the table: what `closest` returns without caves -/
def surface (np : NP) : Nat :=
  let b := fun a => bandIn (edges a) (np (place a))
  lut (b T) (b H) (b E) (b W) (b C)

/-- `best`, `same` and `biome` in the loop of `closest` -/
structure Best where
  best : Int
  same : Bool
  biome : Nat

/-- the round for a cave -/
def Best.next (np : NP) (x : Best) (c : Cave) : Best :=
  if c.dist np < x.best then ⟨c.dist np, false, c.biome⟩ else if c.dist np = x.best then { x with same := true } else x

/-- `closest`. `depth` is false where there can't be any caves -/
def closestBiome (np : NP) (depth : Bool) : Nat :=
  if !depth then surface np
  else
    let x := caves.foldl (Best.next np) ⟨surfaceDist np, false, surface np⟩
    if x.same then climateToBiome np else x.biome

/-! ## From the table to all climates -/

theorem mask_eq (f : Int × Int → Bool) (i : Nat) : (mask f).testBit i = (decide (i < Tables.param.length) && f (param i)) := by
  unfold mask param
  generalize Tables.param = l
  induction l generalizing i with
  | nil => simp
  | cons p l ih =>
    rw [List.foldr_cons]
    cases i with
    | zero => cases h : f p <;> simp [Nat.testBit_zero, h] <;> omega
    | succ i =>
      rw [Nat.testBit_succ, show (2 * l.foldr (fun p r => 2 * r + (f p).toNat) 0 + (f p).toNat) / 2 = l.foldr (fun p r => 2 * r + (f p).toNat) 0 by
        cases f p <;> simp <;> omega, ih i]
      simp

theorem countP_lt {p q : Int → Bool} (h : ∀ x, p x = true → q x = true) {l : List Int} {e : Int} (he : e ∈ l) (hp : p e = false) (hq : q e = true) :
    l.countP p < l.countP q := by
  induction l with
  | nil => cases he
  | cons x l ih =>
    have hle : l.countP p ≤ l.countP q := List.countP_mono_left fun x _ => h x
    rw [List.countP_cons, List.countP_cons]
    rcases List.mem_cons.1 he with rfl | he
    · rw [hp, hq]; simp; omega
    · have := ih he
      have := h x
      cases hx : p x
      · simp; split <;> omega
      · simp [this hx]; omega

/-- A range from edge to edge is as near as the whole climate if it has the band of the value in it, and otherwise further away -/
theorem out_spans {a : Nat} (ha : a < 5) {p : Int × Int} (hp : proper a p = true) (v : Int) :
    (spans a p (bandIn (edges a) v) = true → out v p.1 p.2 = out v (ends a).1 (ends a).2) ∧
    (spans a p (bandIn (edges a) v) = false → out v (ends a).1 (ends a).2 < out v p.1 p.2) := by
  unfold proper at hp
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, List.contains_iff_mem] at hp
  obtain ⟨⟨h1, h2⟩, h3⟩ := hp
  have hin := edges_inside a ha
  unfold spans bandIn
  -- the band is far enough up exactly if the value is, or if the range starts at the lower end
  have low : (edges a).countP (· ≤ p.1) ≤ (edges a).countP (· ≤ v) ↔ p.1 ≤ v ∨ p.1 = (ends a).1 := by
    constructor
    · intro h
      rcases h2 with h2 | h2
      · exact Or.inr h2
      · left
        apply Classical.byContradiction
        intro hn
        have := countP_lt (p := fun x => decide (x ≤ v)) (q := fun x => decide (x ≤ p.1)) (by simp; omega) h2 (by simp; omega) (by simp)
        omega
    · rintro (h | h)
      · exact List.countP_mono_left fun x _ => by simp; omega
      · have : (edges a).countP (fun x => decide (x ≤ p.1)) = 0 := by
          rw [List.countP_eq_zero]; intro x hx; have := hin x hx; simp; omega
        omega
  have high : (edges a).countP (· ≤ v) ≤ (edges a).countP (· < p.2) ↔ v < p.2 ∨ p.2 = (ends a).2 := by
    constructor
    · intro h
      rcases h3 with h3 | h3
      · exact Or.inr h3
      · left
        apply Classical.byContradiction
        intro hn
        have := countP_lt (p := fun x => decide (x < p.2)) (q := fun x => decide (x ≤ v)) (by simp; omega) h3 (by simp) (by simp; omega)
        omega
    · rintro (h | h)
      · exact List.countP_mono_left fun x _ => by simp; omega
      · exact List.countP_mono_left fun x hx => by have := hin x hx; simp; omega
  have lo_le : (ends a).1 ≤ p.1 := by
    rcases h2 with h2 | h2
    · omega
    · have := hin _ h2; omega
  have le_hi : p.2 ≤ (ends a).2 := by
    rcases h3 with h3 | h3
    · omega
    · have := hin _ h3; omega
  constructor
  · intro h
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, low, high] at h
    unfold out
    repeat' split
    all_goals omega
  · intro h
    rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not, low, high] at h
    unfold out
    repeat' split
    all_goals omega

theorem far_eq {v lo hi : Int} (h : lo ≤ hi) : far v lo hi = out v lo hi * out v lo hi := by
  unfold far out
  have : (if v < lo then lo - v else if v ≥ hi then v - hi + 1 else 0) = (if v - hi + 1 > 0 then v - hi + 1 else if lo - v > 0 then lo - v else 0) := by
    repeat' split
    all_goals omega
  rw [this]

theorem square_lt {a b : Int} (h0 : 0 ≤ a) (h : a < b) : a * a < b * b :=
  Int.lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_left (Int.le_of_lt h) h0) (Int.mul_lt_mul_of_pos_right h (by omega))

/-- the distance to a node of the tree -/
def nodeDist (np : NP) (n : Nat) : Int :=
  let d := fun i => out (np i) (param (part n i)).1 (param (part n i)).2
  d 0 * d 0 + d 1 * d 1 + d 2 * d 2 + d 3 * d 3 + d 4 * d 4 + d 5 * d 5

theorem npDist_eq (np : NP) (idx : Nat) : npDist np idx = nodeDist np (node idx) := rfl

/-- a climate that the game can have, with a lot of room: then no sum overflows -/
def Small (np : NP) : Prop := ∀ i, -2 ^ 30 ≤ np i ∧ np i ≤ 2 ^ 30

theorem param_small (i : Nat) : -12000 ≤ (param i).1 ∧ (param i).1 ≤ 12000 ∧ -12000 ≤ (param i).2 ∧ (param i).2 ≤ 12000 := by
  have h : ∀ p ∈ Tables.param, -12000 ≤ p.1 ∧ p.1 ≤ 12000 ∧ -12000 ≤ p.2 ∧ p.2 ≤ 12000 := by decide +kernel
  unfold param
  rw [List.getD_eq_getElem?_getD]
  cases h1 : Tables.param[i]? with
  | none => simp
  | some p => exact h p (List.mem_of_getElem? h1)

theorem nodeDist_lt {np : NP} (h : Small np) (n : Nat) : nodeDist np n < 2 ^ 64 - 1 := by
  have hi : ∀ i, out (np i) (param (part n i)).1 (param (part n i)).2 * out (np i) (param (part n i)).1 (param (part n i)).2 ≤
      (2 ^ 30 + 12001) * (2 ^ 30 + 12001) := by
    intro i
    refine square_mono (out_nonneg _ _ _) ?_
    have := param_small (part n i)
    have := h i
    unfold out
    repeat' split
    all_goals omega
  have h0 := hi 0; have h1 := hi 1; have h2 := hi 2; have h3 := hi 3; have h4 := hi 4; have h5 := hi 5
  unfold nodeDist
  dsimp only
  omega

/-- the first one of the closest nodes is what `climateToBiome` finds -/
theorem climateToBiome_first {np : NP} (h : Small np) {a b : List Nat} {n : Nat} (hl : leafNodes = a ++ n :: b)
    (ha : ∀ m ∈ a, nodeDist np n < nodeDist np m) (hb : ∀ m ∈ b, nodeDist np n ≤ nodeDist np m) :
    climateToBiome np = (n >>> 48) &&& 0xff := by
  rw [← leaves_eq] at hl
  obtain ⟨as, xs, e1, e2, e3⟩ := List.map_eq_append_iff.1 hl
  obtain ⟨x, bs, e4, e5, e6⟩ := List.map_eq_cons_iff.1 e3
  subst e4 e2 e6 e5
  have key : ∀ (best : Nat × Int), nodeDist np (node x) < best.2 → (closest np best leaves).1 = x := by
    intro best hbest
    rw [e1, closest_append]
    have h1 : nodeDist np (node x) < (closest np best as).2 := by
      rcases (closest_le np as best).2.2 with h2 | ⟨h2, h3, _⟩
      · rw [h2]; exact hbest
      · rw [h2, npDist_eq]; exact ha _ (List.mem_map_of_mem h3)
    generalize closest np best as = b1 at h1
    show (closest np (closer np b1 x) bs).1 = x
    unfold closer
    rw [npDist_eq, ite_eq_left h1]
    rcases (closest_le np bs (x, nodeDist np (node x))).2.2 with h2 | ⟨h2, h3, h4⟩
    · rw [h2]
    · rw [h2, npDist_eq] at h4
      have := hb _ (List.mem_map_of_mem h3)
      dsimp only at h4
      omega
  have hg : Good np (0, 2 ^ 64 - 1) := Or.inr fun l => nodeDist_lt h _
  unfold climateToBiome
  have h1 := key (0, 2 ^ 64 - 1) (nodeDist_lt h _)
  rcases search_spec np Tables.steps true 0 _ hg tree_nested with ⟨h2, h3⟩ | ⟨h2, _⟩
  · have h2 : leaves = [0] := h2
    rw [h3]
    have : x = 0 := by
      have hm : x ∈ leaves := by rw [e1]; simp
      rw [h2] at hm; exact List.mem_singleton.1 hm
    rw [this]; rfl
  · rw [h2, show leavesOf Tables.steps true 0 = leaves from rfl, h1]; rfl

/-- and in any case it finds one of the closest -/
theorem climateToBiome_split {np : NP} (h : Small np) : ∃ a n b, leafNodes = a ++ n :: b ∧ climateToBiome np = (n >>> 48) &&& 0xff ∧
    (∀ m ∈ a, nodeDist np n < nodeDist np m) ∧ ∀ m ∈ b, nodeDist np n ≤ nodeDist np m := by
  -- the first of the closest ones
  have first : ∀ (l : List Nat), l ≠ [] → ∃ a n b, l = a ++ n :: b ∧ (∀ m ∈ a, nodeDist np n < nodeDist np m) ∧ ∀ m ∈ b, nodeDist np n ≤ nodeDist np m := by
    intro l
    induction l with
    | nil => intro h; exact absurd rfl h
    | cons x l ih =>
      intro _
      by_cases hl : l = []
      · subst hl; exact ⟨[], x, [], rfl, by simp, by simp⟩
      · obtain ⟨a, n, b, e, h1, h2⟩ := ih hl
        by_cases hx : nodeDist np n < nodeDist np x
        · exact ⟨x :: a, n, b, by rw [e]; rfl, fun m hm => (List.mem_cons.1 hm).elim (fun h => h ▸ hx) (h1 m), h2⟩
        · refine ⟨[], x, l, rfl, by simp, fun m hm => ?_⟩
          rw [e, List.mem_append, List.mem_cons] at hm
          rcases hm with hm | rfl | hm
          · have := h1 m hm; omega
          · omega
          · have := h2 m hm; omega
  obtain ⟨a, n, b, e, h1, h2⟩ := first leafNodes (by
    intro h0
    have := caves_there
    rw [h0] at this
    simp [caves, Tables.caves] at this)
  exact ⟨a, n, b, e, climateToBiome_first h e h1 h2, h1, h2⟩

theorem climateToBiome_min {np : NP} (h : Small np) : ∃ n ∈ leafNodes, climateToBiome np = (n >>> 48) &&& 0xff ∧
    ∀ m ∈ leafNodes, nodeDist np n ≤ nodeDist np m := by
  obtain ⟨a, n, b, e, h0, h1, h2⟩ := climateToBiome_split h
  refine ⟨n, by rw [e]; simp, h0, fun m hm => ?_⟩
  rw [e, List.mem_append, List.mem_cons] at hm
  rcases hm with hm | rfl | hm
  · have := h1 m hm; omega
  · omega
  · exact h2 m hm

theorem cave_dist {c : Cave} (hc : c ∈ caves) {n : Nat} (h : isCave c n = true) (np : NP) :
    nodeDist np n = c.dist np ∧ (n >>> 48) &&& 0xff = c.biome := by
  unfold isCave at h
  rw [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, h1⟩
  have hp : ∀ a, a < 6 → param (part n (place a)) = (c.lo a, c.hi a) := by
    intro a ha
    have := h2 a (List.mem_range.2 ha)
    rw [mask_eq, Bool.and_eq_true, beq_iff_eq] at this
    exact this.2
  have hle := caves_proper c hc
  unfold nodeDist Cave.dist
  rw [far_eq (hle T (by decide)), far_eq (hle H (by decide)), far_eq (hle C (by decide)), far_eq (hle E (by decide)),
    far_eq (hle W (by decide)), far_eq (hle D (by decide))]
  have p0 := hp T (by decide); have p1 := hp H (by decide); have p2 := hp C (by decide)
  have p3 := hp E (by decide); have p4 := hp D (by decide); have p5 := hp W (by decide)
  simp only [place, T, H, C, E, W, D, Nat.reduceEqDiff, ite_true, ite_false] at p0 p1 p2 p3 p4 p5 ⊢
  simp only [p0, p1, p2, p3, p4, p5]
  omega

/-- the depth of the surface biomes that is closer -/
def level (np : NP) : Int := if np (place D) < 5000 then 0 else 10000

/-- the band of the climate value `a` -/
def bandOf (np : NP) (a : Nat) : Nat := bandIn (edges a) (np (place a))

/-- is a surface biome at the closer depth, with the bands of all values in its ranges -/
def covers (np : NP) (n : Nat) : Bool :=
  (mask fun p => spans C p (bandOf np C)).testBit (part n (place C)) &&
  ((mask fun p => spans W p (bandOf np W)).testBit (part n (place W)) &&
  ((mask fun p => spans E p (bandOf np E)).testBit (part n (place E)) &&
  ((mask fun p => spans H p (bandOf np H)).testBit (part n (place H)) &&
  ((mask fun p => spans T p (bandOf np T)).testBit (part n (place T)) &&
   (mask (· == (level np, level np))).testBit (part n (place D))))))

theorem surface_dist {np : NP} {n : Nat} (h : isSurface n = true) :
    surfaceDist np ≤ nodeDist np n ∧ (covers np n = true → nodeDist np n = surfaceDist np) ∧
      (covers np n = false → surfaceDist np < nodeDist np n) := by
  unfold isSurface at h
  rw [Bool.and_eq_true, List.all_eq_true, mask_eq, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at h
  obtain ⟨⟨hd1, hd⟩, ha⟩ := h
  have ends_le : ∀ a < 5, (ends a).1 ≤ (ends a).2 := by decide +kernel
  -- one climate value
  have ax : ∀ a, a < 5 →
      (((mask fun p => spans a p (bandOf np a)).testBit (part n (place a)) = true ∧
        out (np (place a)) (param (part n (place a))).1 (param (part n (place a))).2 *
          out (np (place a)) (param (part n (place a))).1 (param (part n (place a))).2 = far (np (place a)) (ends a).1 (ends a).2) ∨
      ((mask fun p => spans a p (bandOf np a)).testBit (part n (place a)) = false ∧
        far (np (place a)) (ends a).1 (ends a).2 < out (np (place a)) (param (part n (place a))).1 (param (part n (place a))).2 *
          out (np (place a)) (param (part n (place a))).1 (param (part n (place a))).2)) := by
    intro a h5
    have h1 := ha a (List.mem_range.2 h5)
    rw [mask_eq, Bool.and_eq_true] at h1
    have h2 := out_spans h5 h1.2 (np (place a))
    rw [mask_eq, h1.1, Bool.true_and, far_eq (ends_le a h5)]
    cases h3 : spans a (param (part n (place a))) (bandOf np a)
    · right
      have h4 := h2.2 h3
      have h5 := out_nonneg (np (place a)) (ends a).1 (ends a).2
      exact ⟨rfl, square_lt h5 h4⟩
    · left; rw [h2.1 h3]; exact ⟨rfl, rfl⟩
  -- and the depth
  have dep : (((mask (· == (level np, level np))).testBit (part n (place D)) = true ∧
        out (np (place D)) (param (part n (place D))).1 (param (part n (place D))).2 *
          out (np (place D)) (param (part n (place D))).1 (param (part n (place D))).2 = far (np (place D)) (level np) (level np)) ∨
      ((mask (· == (level np, level np))).testBit (part n (place D)) = false ∧
        far (np (place D)) (level np) (level np) < out (np (place D)) (param (part n (place D))).1 (param (part n (place D))).2 *
          out (np (place D)) (param (part n (place D))).1 (param (part n (place D))).2)) := by
    rw [mask_eq, hd1, Bool.true_and, far_eq (Int.le_refl _)]
    have h5 := out_nonneg (np (place D)) (level np) (level np)
    by_cases h1 : param (part n (place D)) = (level np, level np)
    · left; rw [h1]; simp
    · right
      refine ⟨by simpa using h1, ?_⟩
      have h4 : out (np (place D)) (level np) (level np) < out (np (place D)) (param (part n (place D))).1 (param (part n (place D))).2 := by
        unfold level at h1 ⊢
        by_cases h6 : np (place D) < 5000
        · rw [ite_eq_left h6] at h1 ⊢
          rcases hd with hd | hd
          · exact absurd hd h1
          · rw [hd]; unfold out; dsimp only; repeat' split
            all_goals omega
        · rw [ite_eq_right h6] at h1 ⊢
          rcases hd with hd | hd
          · rw [hd]; unfold out; dsimp only; repeat' split
            all_goals omega
          · exact absurd hd h1
      exact square_lt h5 h4
  have a0 := ax T (by decide); have a1 := ax H (by decide); have a2 := ax C (by decide); have a3 := ax E (by decide)
  have a4 := ax W (by decide)
  have hs : surfaceDist np = far (np (place T)) (ends T).1 (ends T).2 + far (np (place H)) (ends H).1 (ends H).2 + far (np (place C)) (ends C).1 (ends C).2 +
    far (np (place E)) (ends E).1 (ends E).2 + far (np (place W)) (ends W).1 (ends W).2 + far (np (place D)) (level np) (level np) := rfl
  have hn : nodeDist np n = out (np (place T)) (param (part n (place T))).1 (param (part n (place T))).2 * out (np (place T)) (param (part n (place T))).1 (param (part n (place T))).2
    + out (np (place H)) (param (part n (place H))).1 (param (part n (place H))).2 * out (np (place H)) (param (part n (place H))).1 (param (part n (place H))).2
    + out (np (place C)) (param (part n (place C))).1 (param (part n (place C))).2 * out (np (place C)) (param (part n (place C))).1 (param (part n (place C))).2
    + out (np (place E)) (param (part n (place E))).1 (param (part n (place E))).2 * out (np (place E)) (param (part n (place E))).1 (param (part n (place E))).2
    + out (np (place D)) (param (part n (place D))).1 (param (part n (place D))).2 * out (np (place D)) (param (part n (place D))).1 (param (part n (place D))).2
    + out (np (place W)) (param (part n (place W))).1 (param (part n (place W))).2 * out (np (place W)) (param (part n (place W))).1 (param (part n (place W))).2 := rfl
  rw [hs, hn]
  unfold covers
  clear hs hn ax ha hd hd1
  refine ⟨?_, ?_, ?_⟩
  · omega
  · intro hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨c2, c4, c3, c1, c0, cd⟩ := hc
    rw [c0] at a0; rw [c1] at a1; rw [c2] at a2; rw [c3] at a3; rw [c4] at a4; rw [cd] at dep
    simp only [true_and, Bool.true_eq_false, false_and, or_false] at a0 a1 a2 a3 a4 dep
    omega
  · intro hc
    simp only [Bool.and_eq_false_iff] at hc
    rcases hc with hc | hc | hc | hc | hc | hc
    · rw [hc] at a2; simp only [Bool.false_eq_true, false_and, true_and, false_or] at a2; omega
    · rw [hc] at a4; simp only [Bool.false_eq_true, false_and, true_and, false_or] at a4; omega
    · rw [hc] at a3; simp only [Bool.false_eq_true, false_and, true_and, false_or] at a3; omega
    · rw [hc] at a1; simp only [Bool.false_eq_true, false_and, true_and, false_or] at a1; omega
    · rw [hc] at a0; simp only [Bool.false_eq_true, false_and, true_and, false_or] at a0; omega
    · rw [hc] at dep; simp only [Bool.false_eq_true, false_and, true_and, false_or] at dep; omega

theorem bandIn_lt {e : List Int} (v : Int) : bandIn e v < e.length + 1 := Nat.lt_succ_of_le List.countP_le_length

/-- the first leaf that covers a climate has the biome in the table -/
theorem table_first (np : NP) : ∃ a n b, leafNodes = a ++ n :: b ∧ (∀ m ∈ a, covers np m = false) ∧ covers np n = true ∧
    (n >>> 48) &&& 0xff = surface np := by
  have hok : tableOk (atDepth (level np)) = true := by
    unfold level; split
    · exact table_ok.1
    · exact table_ok.2
  unfold tableOk tablePart at hok
  simp only [List.all_eq_true, List.mem_range] at hok
  have h1 := hok (bandOf np T) (bandIn_lt _) (bandOf np H) (bandIn_lt _) (bandOf np E) (bandIn_lt _) (bandOf np W) (bandIn_lt _)
    (bandOf np C) (bandIn_lt _)
  have hf : ∀ (m i : Nat) (l : List Nat), having m i l = l.filter fun n => m.testBit (part n i) := fun _ _ _ => rfl
  unfold atDepth at h1
  simp only [hf, List.filter_filter] at h1
  split at h1
  · cases h1
  · rename_i n r he
    obtain ⟨a, b, e1, e2, e3, _⟩ := List.filter_eq_cons_iff.1 he
    refine ⟨a, n, b, e1, fun m hm => ?_, ?_, ?_⟩
    · have := e2 m hm
      unfold covers
      exact Bool.eq_false_iff.2 this
    · unfold covers
      exact e3
    · exact eq_of_beq h1

theorem kind {n : Nat} (h : n ∈ leafNodes) : isSurface n = true ∨ ∃ c ∈ caves, isCave c n = true := by
  have := leaf_kinds
  rw [List.all_eq_true] at this
  have := this n h
  rw [Bool.or_eq_true, List.any_eq_true] at this
  exact this

/-- what `best`, `same` and `biome` are after some of the caves -/
structure Best.Ok (np : NP) (cs : List Cave) (x : Best) : Prop where
  top : x.best ≤ surfaceDist np
  all : ∀ c ∈ cs, x.best ≤ c.dist np
  one : x.same = false → (x.best = surfaceDist np ∧ x.biome = surface np ∧ ∀ c ∈ cs, surfaceDist np < c.dist np) ∨
    ((∃ c ∈ cs, x.best = c.dist np ∧ x.best < surfaceDist np) ∧ ∀ c ∈ cs, c.dist np = x.best → c.biome = x.biome)

theorem Best.next_ok {np : NP} {cs : List Cave} {x : Best} (h : Best.Ok np cs x) (c : Cave) : Best.Ok np (cs ++ [c]) (x.next np c) := by
  have hm : ∀ {P : Cave → Prop}, (∀ d ∈ cs, P d) → P c → ∀ d ∈ cs ++ [c], P d := by
    intro P h1 h2 d hd
    rcases List.mem_append.1 hd with hd | hd
    · exact h1 d hd
    · rw [List.mem_singleton.1 hd]; exact h2
  have top := h.top
  unfold Best.next
  split
  · rename_i h1
    refine ⟨by dsimp only; omega, hm (fun d hd => by have := h.all d hd; dsimp only; omega) (Int.le_refl _), fun _ => Or.inr ⟨⟨c, by simp, rfl, by dsimp only; omega⟩, ?_⟩⟩
    refine hm (fun d hd h2 => ?_) fun _ => rfl
    have := h.all d hd
    dsimp only at h2
    omega
  · split
    · rename_i h1 h2
      exact ⟨top, hm h.all (by dsimp only; omega), fun h3 => by cases h3⟩
    · rename_i h1 h2
      refine ⟨top, hm h.all (by omega), fun h3 => ?_⟩
      rcases h.one h3 with ⟨h4, h5, h6⟩ | ⟨⟨d, hd, h4, h5⟩, h6⟩
      · exact Or.inl ⟨h4, h5, hm h6 (by omega)⟩
      · exact Or.inr ⟨⟨d, by simp [hd], h4, h5⟩, hm h6 fun h7 => absurd h7 h2⟩

/-- **The fast lookup is right.** For every climate, `closest` in fast.c gives the biome that `climateToBiome` finds in the
tree of the game -/
theorem closest_eq {np : NP} (h : Small np) : closestBiome np true = climateToBiome np := by
  have fold : ∀ (l cs : List Cave) (x : Best), Best.Ok np cs x → Best.Ok np (cs ++ l) (l.foldl (Best.next np) x) := by
    intro l
    induction l with
    | nil => intro cs x h; simpa using h
    | cons c l ih =>
      intro cs x h
      have := ih (cs ++ [c]) (x.next np c) (Best.next_ok h c)
      rw [List.append_assoc] at this
      exact this
  have hx := fold caves [] ⟨surfaceDist np, false, surface np⟩ ⟨Int.le_refl _, by simp, fun _ => Or.inl ⟨rfl, rfl, by simp⟩⟩
  rw [List.nil_append] at hx
  unfold closestBiome
  dsimp only [Bool.not_true]
  rw [ite_eq_right (by simp)]
  generalize caves.foldl (Best.next np) ⟨surfaceDist np, false, surface np⟩ = x at hx
  cases hs : x.same
  · rw [ite_eq_right (by simp)]
    rcases hx.one hs with ⟨h1, h2, h3⟩ | ⟨⟨c, hc, h1, h2⟩, h3⟩
    · obtain ⟨a, n, b, e, h4, h5, h6⟩ := table_first np
      have hl : ∀ m ∈ leafNodes, surfaceDist np ≤ nodeDist np m ∧ (covers np m = false → surfaceDist np < nodeDist np m) := by
        intro m hm
        rcases kind hm with hk | ⟨d, hd, hk⟩
        · exact ⟨(surface_dist hk).1, (surface_dist hk).2.2⟩
        · have := h3 d hd
          rw [(cave_dist hd hk np).1]; exact ⟨by omega, fun _ => this⟩
      have hn : nodeDist np n = surfaceDist np := by
        rcases kind (n := n) (by rw [e]; simp) with hk | ⟨d, hd, hk⟩
        · exact (surface_dist hk).2.1 h5
        · -- a cave can't be at the depth of the surface
          exfalso
          have hD : ∀ c ∈ caves, (c.lo D, c.hi D) ≠ (0, 0) ∧ (c.lo D, c.hi D) ≠ (10000, 10000) := by decide +kernel
          unfold isCave at hk
          rw [Bool.and_eq_true, List.all_eq_true] at hk
          have h7 := hk.2 D (List.mem_range.2 (by decide))
          rw [mask_eq, Bool.and_eq_true, beq_iff_eq] at h7
          unfold covers at h5
          simp only [Bool.and_eq_true] at h5
          have h8 := h5.2.2.2.2.2
          rw [mask_eq, Bool.and_eq_true, beq_iff_eq, h7.2] at h8
          have := hD d hd
          unfold level at h8
          split at h8
          · exact this.1 h8.2
          · exact this.2 h8.2
      rw [h2, ← h6]
      symm
      refine climateToBiome_first h e (fun m hm => ?_) fun m hm => ?_
      · rw [hn]; exact (hl m (by rw [e]; simp [hm])).2 (h4 m hm)
      · rw [hn]; exact (hl m (by rw [e]; simp [hm])).1
    · obtain ⟨n, hn, h4, h5⟩ := climateToBiome_min h
      have h6 := caves_there
      rw [List.all_eq_true] at h6
      obtain ⟨m, hm, h7⟩ := List.any_eq_true.1 (h6 c hc)
      have h8 := h5 m hm
      rw [(cave_dist hc h7 np).1] at h8
      rcases kind hn with hk | ⟨d, hd, hk⟩
      · have := (surface_dist (np := np) hk).1; omega
      · obtain ⟨h9, h10⟩ := cave_dist hd hk np
        have := hx.all d hd
        rw [h4, h10, h3 d hd (by omega)]
  · rw [ite_eq_left rfl]

end MeasureProof
