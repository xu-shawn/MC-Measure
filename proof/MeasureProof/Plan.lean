import MeasureProof.Contest

/-! # What to look for

`Plan` in fast.h says what a cell is by the bands that its climate values are in, for one biome. `plan_ok` at the end says
that this is what `exact_state` in fast.c would find without caves.

A combination of bands is a list here, the band of `ax[0]` first. In C it is one number made of these. -/

namespace MeasureProof

/-- the state of a cell that is not known yet -/
def NONE : Nat := 255

/-- `crosses` -/
def crosses (biome b : Nat) : Bool := ((Tables.bridges.find? (·.1 == biome)).map (·.2.contains b)).getD false

/-- `np[5] = np[5] >= 0 ? 501 : -501`: what decides which biome would be there without the river -/
def bankOf (np : NP) : NP := fun i => if i = place W then (if np (place W) ≥ 0 then 501 else -501) else np i

/-- `exact_state` for a climate, when `find` gives the biome of a climate: 2 the biome, 1 a river it bridges, 0 anything else -/
def stateOf (find : NP → Nat) (biome : Nat) (np : NP) : Nat :=
  if find np = biome then 2
  else if !crosses biome (find np) || np (place W) > 500 || np (place W) < -500 then 0
  else if find (bankOf np) = biome then 1 else 0

/-! ## Combinations of bands -/

/-- a band for every climate value -/
abbrev Bands := Nat → Nat

/-- `r->lut[i]` -/
def lutAt (b : Bands) : Nat := lut (b T) (b H) (b E) (b W) (b C)

def Bands.set (b : Bands) (a k : Nat) : Bands := fun i => if i = a then k else b i

/-- `st[i]` in `plan_init` -/
def st (biome : Nat) (b : Bands) : Nat :=
  let low := bandIn (edges W) (-501)
  let nought := bandIn (edges W) (-1)
  let high := bandIn (edges W) 501
  if crosses biome (lutAt b) && b W > low && b W < high && lutAt (b.set W (if b W ≤ nought then low else high)) == biome then 1
  else if lutAt b = biome then 2 else 0

/-- all combinations, `for (int i = 0; i < total; i++)` -/
def allBands : List Bands :=
  (List.range ((edges T).length + 1)).flatMap fun t => (List.range ((edges H).length + 1)).flatMap fun h =>
    (List.range ((edges E).length + 1)).flatMap fun e => (List.range ((edges W).length + 1)).flatMap fun w =>
      (List.range ((edges C).length + 1)).map fun c => fun a => if a = T then t else if a = H then h else if a = C then c else if a = E then e else w

/-- `need[a][k]`: does edge `k` change anything -/
def need (biome a k : Nat) : Bool := allBands.any fun b => b a == k + 1 && st biome b != st biome (b.set a k)

/-- the edges that do, by their number -/
def kept (biome a : Nat) : List Nat := (List.range (edges a).length).filter (need biome a)

/-- `first[a][k]`: the first of the bands that are together in band `k` of the plan -/
def firstOf (kept : List Nat) (k : Nat) : Nat := (0 :: kept.map (· + 1)).getD k 0

/-- `Plan`, without the parts for caves -/
structure Plan where
  /-- the climate values that matter besides continentalness, in the order they are tried -/
  ax : List Nat
  /-- `e[a]`, `ne[a]` of them -/
  e : Nat → List Rat
  /-- `known[k][q]`, where `q` has `k + 1` bands -/
  known : List Nat → Nat
  /-- byte `k` of `row[q]` -/
  row : List Nat → Nat → Nat

def Plan.ne (p : Plan) (a : Nat) : Nat := (p.e a).length

/-- all ways to go on with the bands of some more climate values -/
def exts (n : Nat → Nat) : List Nat → List (List Nat)
  | [] => [[]]
  | a :: l => (List.range (n a + 1)).flatMap fun j => (exts n l).map (j :: ·)

/-- what `same` and `known` find out about a list of states -/
def common : List Nat → Nat
  | [] => 0
  | v :: l => if l.all (· == v) then v else NONE

/-- the bands that combination `q` and band `k` of continentalness start with: `base + first[C][k]` -/
def baseOf (kept : Nat → List Nat) (ax q : List Nat) (k : Nat) : Bands := fun a =>
  firstOf (kept a) (if a = C then k else q.getD (ax.idxOf a) 0)

/-- `plan_init` when it knows which edges to keep -/
def planOf (F : Floats) (biome : Nat) (ax : List Nat) (kept : Nat → List Nat) : Plan :=
  let ne := fun a => (kept a).length
  let row := fun q k => st biome (baseOf kept ax q k)
  { ax := ax
    e := fun a => (kept a).map fun k => let e := (edges a).getD k 0; if e ≤ 0 then F.next (e - 1) else e
    known := fun q => common ((exts ne (ax.drop q.length)).flatMap fun s => (List.range (ne C + 1)).map fun k => row (q ++ s) k)
    row := row }

/-- `plan_init` for a surface biome. `ax` is sorted by what the values cost there, here it can be in any order -/
def planInit (F : Floats) (biome : Nat) (ax : List Nat) : Plan := planOf F biome ax (kept biome)

/-- `ax` has the climate values that have edges, without continentalness -/
def Order (biome : Nat) (ax : List Nat) : Prop :=
  ax.Nodup ∧ ∀ a, a ∈ ax ↔ (a = T ∨ a = H ∨ a = E ∨ a = W) ∧ kept biome a ≠ []

/-! ## The plan is right -/

theorem bridge_other : ∀ p ∈ Tables.bridges, p.2.contains p.1 = false := by decide +kernel

theorem crosses_other (biome : Nat) : crosses biome biome = false := by
  unfold crosses
  cases h : Tables.bridges.find? (·.1 == biome) with
  | none => rfl
  | some p =>
    have h1 := List.find?_some h
    have h2 := bridge_other p (List.mem_of_find?_eq_some h)
    rw [beq_iff_eq] at h1
    rw [h1] at h2
    exact h2

/-- in a list where a property never comes back, it counts the first places -/
theorem count_first {α : Type} {p : α → Bool} : ∀ {l : List α}, l.Pairwise (fun a b => p b = true → p a = true) →
    ∀ k (h : k < l.length), p l[k] = true ↔ k < l.countP p
  | [], _, k, h => by simp at h
  | a :: l, hp, k, h => by
    rw [List.pairwise_cons] at hp
    rw [List.countP_cons]
    cases k with
    | zero =>
      simp only [List.getElem_cons_zero]
      constructor
      · intro h1; rw [h1]; simp
      · intro h1
        cases ha : p a
        · have : l.countP p = 0 := by
            rw [List.countP_eq_zero]; intro b hb hpb
            have := hp.1 b hb hpb; rw [ha] at this; cases this
          rw [ha, this] at h1; simp at h1
        · rfl
    | succ k =>
      simp only [List.getElem_cons_succ]
      have ih := count_first hp.2 k (by simpa using h)
      rw [ih]
      constructor
      · intro h1
        have h2 := ih.2 h1
        rw [hp.1 _ (List.getElem_mem _) h2]; simp; omega
      · intro h1; split at h1 <;> omega

theorem edges_sorted : ∀ a < 5, (edges a).Pairwise (· < ·) := by decide +kernel

theorem edge_iff {a : Nat} (ha : a < 5) (v : Int) {k : Nat} (hk : k < (edges a).length) : (edges a)[k] ≤ v ↔ k < bandIn (edges a) v := by
  have := count_first (p := fun e : Int => decide (e ≤ v)) (l := edges a)
    ((edges_sorted a ha).imp fun {x y} h => by simp only [decide_eq_true_eq]; omega) k hk
  rw [decide_eq_true_eq] at this
  exact this

theorem edge_small : ∀ a < 5, ∀ k, (h : k < (edges a).length) → -16777215 ≤ (edges a)[k] := by decide +kernel

theorem st_congr (biome : Nat) {b b' : Bands} (h : ∀ a < 5, b a = b' a) : st biome b = st biome b' := by
  have h0 := h T (by decide); have h1 := h H (by decide); have h2 := h C (by decide); have h3 := h E (by decide); have h4 := h W (by decide)
  have e : lutAt b = lutAt b' := by unfold lutAt; rw [h0, h1, h2, h3, h4]
  have e' : ∀ k, lutAt (b.set W k) = lutAt (b'.set W k) := by
    intro k; unfold lutAt Bands.set; simp only [T, H, C, E, W, Nat.reduceEqDiff, ite_true, ite_false] at *; rw [h0, h1, h2, h3]
  unfold st; dsimp only; rw [e, h4, e']

theorem mem_allBands {b : Bands} (h : ∀ a < 5, b a ≤ (edges a).length) : ∃ b' ∈ allBands, ∀ a < 5, b' a = b a := by
  refine ⟨fun a => if a = T then b T else if a = H then b H else if a = C then b C else if a = E then b E else b W, ?_, ?_⟩
  · unfold allBands
    simp only [List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨b T, Nat.lt_succ_of_le (h T (by decide)), b H, Nat.lt_succ_of_le (h H (by decide)), b E, Nat.lt_succ_of_le (h E (by decide)),
      b W, Nat.lt_succ_of_le (h W (by decide)), b C, Nat.lt_succ_of_le (h C (by decide)), rfl⟩
  · intro a ha
    have : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> rfl

/-- an edge that isn't kept doesn't change anything -/
theorem not_needed {biome a k : Nat} (ha : a < 5) (hk : k < (edges a).length) (hn : k ∉ kept biome a) {b : Bands}
    (hb : ∀ i < 5, b i ≤ (edges i).length) (hba : b a = k + 1) : st biome b = st biome (b.set a k) := by
  apply Classical.byContradiction
  intro h
  apply hn
  unfold kept
  rw [List.mem_filter]
  refine ⟨List.mem_range.2 hk, ?_⟩
  unfold need
  rw [List.any_eq_true]
  obtain ⟨b', hm, he⟩ := mem_allBands hb
  refine ⟨b', hm, ?_⟩
  rw [st_congr biome (b := b') (b' := b) he, st_congr biome (b := b'.set a k) (b' := b.set a k) (fun i hi => by
    unfold Bands.set; split
    · rfl
    · exact he i hi), he a ha, hba]
  simp [h]

theorem kept_sorted (biome a : Nat) : (kept biome a).Pairwise (· < ·) := List.pairwise_lt_range.filter _

/-- the band of the plan that band `b` of the table is in -/
def posOf (biome a b : Nat) : Nat := (kept biome a).countP (· < b)

theorem firstOf_spec (biome a b : Nat) : firstOf (kept biome a) (posOf biome a b) ≤ b ∧
    ∀ k, firstOf (kept biome a) (posOf biome a b) ≤ k → k < b → k ∉ kept biome a := by
  have hs := kept_sorted biome a
  unfold firstOf posOf
  generalize kept biome a = l at *
  have hc := count_first (p := fun k : Nat => decide (k < b)) (hs.imp fun {x y} h => by simp only [decide_eq_true_eq]; omega)
  have hle : l.countP (fun k => decide (k < b)) ≤ l.length := List.countP_le_length
  cases hn : l.countP (fun k => decide (k < b)) with
  | zero =>
    rw [List.getD_cons_zero]
    refine ⟨Nat.zero_le _, fun k _ h1 h2 => ?_⟩
    have := List.countP_eq_zero.1 hn k h2
    simp at this; omega
  | succ m =>
    rw [hn] at hc hle
    have hm : m < l.length := by omega
    have e : (0 :: l.map (· + 1)).getD (m + 1) 0 = l[m] + 1 := by simp [hm]
    rw [e]
    have h1 := (hc m hm).2 (by omega)
    rw [decide_eq_true_eq] at h1
    refine ⟨h1, fun k h2 h3 h4 => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h4
    have h5 := (hc i hi).1 (by simpa using h3)
    have := List.pairwise_iff_getElem.1 hs i m hi hm
    by_cases h6 : i = m
    · subst h6; omega
    · have := this (by omega); omega

/-- going down to the first band that is together with it doesn't change the state -/
theorem st_first {biome a : Nat} (ha : a < 5) (f : Nat) : ∀ (n : Nat) (b : Bands), (∀ i < 5, b i ≤ (edges i).length) → b a = f + n →
    (∀ k, f ≤ k → k < b a → k ∉ kept biome a) → st biome (b.set a f) = st biome b
  | 0, b, _, h1, _ => st_congr biome fun i _ => by
      unfold Bands.set; split
      · rename_i h; rw [h, h1]; rfl
      · rfl
  | n + 1, b, h, h1, h2 => by
    have e := not_needed ha (k := f + n) (by have := h a ha; omega) (h2 (f + n) (by omega) (by omega)) h (by omega)
    rw [e, ← st_first ha f n (b.set a (f + n))]
    · refine st_congr biome fun i _ => ?_
      unfold Bands.set; split
      · rfl
      · rfl
    · intro i hi; unfold Bands.set; split
      · rename_i hia; have := h a ha; rw [hia]; omega
      · exact h i hi
    · unfold Bands.set; rw [ite_eq_left rfl]
    · intro k h3 h4
      have : k < f + n := by unfold Bands.set at h4; rwa [ite_eq_left rfl] at h4
      exact h2 k h3 (by omega)

/-- so the first bands have the state of all bands that are together with them -/
theorem st_all (biome : Nat) {b : Bands} (h : ∀ i < 5, b i ≤ (edges i).length) :
    st biome (fun a => firstOf (kept biome a) (posOf biome a (b a))) = st biome b := by
  have step : ∀ (a : Nat), a < 5 → ∀ c : Bands, (∀ i < 5, c i ≤ (edges i).length) → c a = b a →
      st biome (c.set a (firstOf (kept biome a) (posOf biome a (b a)))) = st biome c ∧
        ∀ i < 5, (c.set a (firstOf (kept biome a) (posOf biome a (b a)))) i ≤ (edges i).length := by
    intro a ha c hc he
    obtain ⟨f1, f2⟩ := firstOf_spec biome a (b a)
    refine ⟨st_first ha _ (b a - firstOf (kept biome a) (posOf biome a (b a))) c hc (by omega) (by rw [he]; exact f2), fun i hi => ?_⟩
    unfold Bands.set; split
    · rename_i hia; have := h a ha; rw [hia]; omega
    · exact hc i hi
  obtain ⟨e0, g0⟩ := step T (by decide) b h rfl
  obtain ⟨e1, g1⟩ := step H (by decide) _ g0 rfl
  obtain ⟨e2, g2⟩ := step C (by decide) _ g1 rfl
  obtain ⟨e3, g3⟩ := step E (by decide) _ g2 rfl
  obtain ⟨e4, _⟩ := step W (by decide) _ g3 rfl
  rw [← e0, ← e1, ← e2, ← e3, ← e4]
  refine st_congr biome fun a ha => ?_
  have : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem bandOf_le (np : NP) (a : Nat) : bandOf np a ≤ (edges a).length := List.countP_le_length

theorem lutAt_congr {b b' : Bands} (h : ∀ a < 5, b a = b' a) : lutAt b = lutAt b' := by
  unfold lutAt
  rw [h T (by decide), h H (by decide), h C (by decide), h E (by decide), h W (by decide)]

theorem surface_eq (np : NP) : surface np = lutAt (bandOf np) := by unfold surface lutAt bandOf; dsimp only

/-- the state in the table is what `exact_state` finds with the surface biomes -/
theorem st_bandOf (biome : Nat) (np : NP) : st biome (bandOf np) = stateOf surface biome np := by
  have e : ∀ k v, (h : k < (edges W).length) → (edges W)[k] = v → (v ≤ np (place W) ↔ k < bandOf np W) := by
    intro k v h1 h2; rw [← h2]; exact edge_iff (by decide) _ h1
  have h5 := e 5 (-500) (by decide) (by decide +kernel)
  have h6 := e 6 0 (by decide) (by decide +kernel)
  have h8 := e 8 501 (by decide) (by decide +kernel)
  have l5 : bandIn (edges W) (-501) = 5 := by decide +kernel
  have l6 : bandIn (edges W) (-1) = 6 := by decide +kernel
  have l9 : bandIn (edges W) 501 = 9 := by decide +kernel
  have es : lutAt (bandOf np) = surface np := (surface_eq np).symm
  have eb : lutAt (Bands.set (bandOf np) W (if bandOf np W ≤ 6 then 5 else 9)) = surface (bankOf np) := by
    have hw : bandOf (bankOf np) W = if bandOf np W ≤ 6 then 5 else 9 := by
      unfold bandOf bankOf at *
      rw [ite_eq_left rfl]
      by_cases h : np (place W) ≥ 0
      · rw [ite_eq_left h, l9, ite_eq_right (by have := h6.1 h; omega)]
      · rw [ite_eq_right h, l5, ite_eq_left (by have := mt h6.2 h; omega)]
    rw [← hw, surface_eq]
    refine lutAt_congr fun a ha => ?_
    unfold Bands.set
    split
    · rename_i h; rw [h]
    · rename_i h
      have h' : place a ≠ place W := by
        unfold place W D at *; repeat' split
        all_goals omega
      unfold bandOf bankOf; rw [ite_eq_right h']
  unfold st stateOf
  dsimp only
  rw [l5, l6, l9, eb, es]
  by_cases h1 : surface np = biome
  · rw [ite_eq_left h1, ite_eq_left h1, h1, crosses_other]; simp
  · rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : crosses biome (surface np) = true
    · rw [h2]
      by_cases h3 : np (place W) > 500 ∨ np (place W) < -500
      · rw [ite_eq_right, ite_eq_left]
        · simpa using h3
        · simp only [Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]; omega
      · have : (decide (bandOf np W > 5) = true) ∧ decide (bandOf np W < 9) = true := by
          simp only [decide_eq_true_eq]; omega
        rw [this.1, this.2]
        simp only [Bool.true_and, beq_iff_eq, Bool.not_true, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq, h3, ite_false]
    · rw [Bool.eq_false_iff.2 h2]; simp

theorem common_spec {l : List Nat} (h : common l ≠ NONE) : ∀ x ∈ l, x = common l := by
  cases l with
  | nil => simp
  | cons v l =>
    have e : common (v :: l) = if l.all (· == v) then v else NONE := rfl
    rw [e] at h ⊢
    by_cases h1 : (l.all (· == v)) = true
    · rw [ite_eq_left h1]
      rw [List.all_eq_true] at h1
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · rfl
      · exact beq_iff_eq.1 (h1 x hx)
    · rw [ite_eq_right h1] at h; exact absurd rfl h

theorem common_all {l : List Nat} {c : Nat} (h0 : l ≠ []) (h : ∀ x ∈ l, x = c) : common l = c := by
  cases l with
  | nil => exact absurd rfl h0
  | cons v l =>
    have hv := h v List.mem_cons_self
    show (if l.all (· == v) then v else NONE) = c
    rw [ite_eq_left, hv]
    rw [List.all_eq_true]
    intro x hx
    rw [beq_iff_eq, hv]; exact h x (List.mem_cons_of_mem _ hx)

theorem exts_some (n : Nat → Nat) : ∀ l : List Nat, ∃ s, s ∈ exts n l
  | [] => ⟨[], by simp [exts]⟩
  | a :: l => by
    obtain ⟨s, hs⟩ := exts_some n l
    exact ⟨0 :: s, List.mem_flatMap.2 ⟨0, by simp, List.mem_map.2 ⟨s, hs, rfl⟩⟩⟩

theorem mem_exts {n : Nat → Nat} {a : Nat} {l s : List Nat} {j : Nat} : j :: s ∈ exts n (a :: l) ↔ j ≤ n a ∧ s ∈ exts n l := by
  show _ ∈ (List.range (n a + 1)).flatMap _ ↔ _
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.cons.injEq]
  constructor
  · rintro ⟨j', h1, s', h2, rfl, rfl⟩; exact ⟨by omega, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨j, by omega, s, h2, rfl, rfl⟩

/-- the climate of a cell in whole numbers. `v`: the five values as floats, before they are rounded towards 0 -/
def npOf (v : Nat → Rat) (depth : Int) : NP := fun i => if i = 4 then depth else if i = 5 then trunc (v W) else if i < 4 then trunc (v i) else 0

theorem npOf_place (v : Nat → Rat) (depth : Int) {a : Nat} (ha : a < 5) : npOf v depth (place a) = trunc (v a) := by
  have : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> rfl

/-- the band of a float: how many edges of the plan are not over it -/
def Plan.bandAt (p : Plan) (v : Nat → Rat) (a : Nat) : Nat := (p.e a).countP fun e => decide (e ≤ v a)

/-- what tile.c relies on in a plan. `S v` is what a cell with the climate `v` is, as if there were no caves -/
structure PlanOk (F : Floats) (p : Plan) (S : (Nat → Rat) → Nat) : Prop where
  axes : p.ax.Nodup ∧ ∀ a ∈ p.ax, a < 5 ∧ a ≠ C
  /-- the edges go up -/
  edge : ∀ a < 5, ∀ v, F.is v → (p.e a).Pairwise fun x y => y ≤ v → x ≤ v
  row : ∀ v : Nat → Rat, (∀ a < 5, F.is (v a)) → p.row (p.ax.map (p.bandAt v)) (p.bandAt v C) = S v
  known : ∀ q, p.known q ≠ NONE → ∀ s ∈ exts p.ne (p.ax.drop q.length), ∀ k ≤ p.ne C, p.row (q ++ s) k = p.known q
  state : ∀ v, S v ≠ NONE
  known_all : ∀ q c, (∀ s ∈ exts p.ne (p.ax.drop q.length), ∀ k ≤ p.ne C, p.row (q ++ s) k = c) → p.known q = c

theorem other_axes {a : Nat} (ha : a < 5) (hc : a ≠ C) : a = T ∨ a = H ∨ a = E ∨ a = W := by unfold C at hc; unfold T H E W; omega

/-- **The plan is right**: the bands of the climate before it is rounded decide what `exact_state` finds on the surface -/
theorem plan_ok (F : Floats) (biome : Nat) {ax : List Nat} (h : Order biome ax) :
    PlanOk F (planInit F biome ax) fun v => stateOf surface biome (npOf v 0) := by
  -- an edge of the plan is reached exactly when the whole number is at the edge in the table
  have reach : ∀ a < 5, ∀ v, F.is v → ∀ k ∈ kept biome a,
      ((if (edges a).getD k 0 ≤ 0 then F.next (((edges a).getD k 0 : Int) - 1) else (((edges a).getD k 0 : Int) : Rat)) ≤ v ↔ k < bandIn (edges a) (trunc v)) := by
    intro a ha v hv k hk
    have hk : k < (edges a).length := List.mem_range.1 (List.mem_filter.1 hk).1
    rw [← edge_iff ha (trunc v) hk, show (edges a).getD k 0 = (edges a)[k] by simp [hk]]
    split
    · rename_i h1; rw [F.next_spec _ (by have := edge_small a ha k hk; omega) (by omega) _ hv, trunc_ge_nonpos h1]; push_cast; rfl
    · rename_i h1; rw [trunc_ge_pos (by omega)]
  have pos : ∀ a < 5, ∀ v : Nat → Rat, F.is (v a) → (planInit F biome ax).bandAt v a = posOf biome a (bandOf (npOf v 0) a) := by
    intro a ha v hv
    unfold Plan.bandAt planInit planOf posOf bandOf
    dsimp only
    rw [List.countP_map, npOf_place v 0 ha]
    refine List.countP_congr fun k hk => ?_
    simp only [Function.comp, decide_eq_true_eq]
    exact reach a ha (v a) hv k hk
  refine ⟨⟨h.1, fun a ha => ?_⟩, fun a ha v hv => ?_, fun v hv => ?_, fun q hq s hs k hk => ?_, fun v => ?_, fun q c hc => ?_⟩
  · rcases ((h.2 a).1 ha).1 with rfl | rfl | rfl | rfl <;> decide
  · show List.Pairwise _ ((kept biome a).map _)
    rw [List.pairwise_map]
    refine (kept_sorted biome a).imp_of_mem fun {x y} hx hy hxy h1 => ?_
    have := (reach a ha v hv y hy).1 h1
    exact (reach a ha v hv x hx).2 (by omega)
  · rw [← st_bandOf, ← st_all biome fun a _ => bandOf_le _ a]
    refine st_congr biome fun a ha => ?_
    show firstOf (kept biome a) _ = _
    congr 1
    by_cases hc : a = C
    · rw [ite_eq_left hc, ← hc]; exact pos a ha v (hv a ha)
    · rw [ite_eq_right hc]
      by_cases hm : a ∈ ax
      · have hi := List.idxOf_lt_length_iff.2 hm
        show (ax.map _).getD (ax.idxOf a) 0 = _
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem_idxOf hi]
        exact pos a ha v (hv a ha)
      · have hk : kept biome a = [] := by
          apply Classical.byContradiction
          intro hk
          exact hm ((h.2 a).2 ⟨other_axes ha hc, hk⟩)
        show (ax.map _).getD (ax.idxOf a) 0 = _
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [List.length_map]; exact Nat.le_of_not_lt (mt List.idxOf_lt_length_iff.1 hm))]
        unfold posOf; rw [hk]; rfl
  · refine common_spec hq _ ?_
    rw [List.mem_flatMap]
    have hl : (planInit F biome ax).ne = fun a => (kept biome a).length := by funext a; exact List.length_map _
    rw [hl] at hs hk
    exact ⟨s, hs, List.mem_map.2 ⟨k, List.mem_range.2 (by dsimp only at hk ⊢; omega), rfl⟩⟩
  · unfold stateOf NONE; repeat' split
    all_goals decide
  · have hl : (planInit F biome ax).ne = fun a => (kept biome a).length := by funext a; exact List.length_map _
    rw [hl] at hc
    refine common_all ?_ ?_
    · intro h0
      obtain ⟨s, hs⟩ := exts_some (fun a => (kept biome a).length) (ax.drop q.length)
      rw [List.flatMap_eq_nil_iff] at h0
      have := h0 s hs
      simp at this
    · intro x hx
      obtain ⟨s, hs, hx⟩ := List.mem_flatMap.1 hx
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
      exact hc s hs k (Nat.le_of_lt_succ (List.mem_range.1 hk))

end MeasureProof
