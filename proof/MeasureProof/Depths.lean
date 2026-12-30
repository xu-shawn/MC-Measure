import MeasureProof.Cells

/-! # Caves, and whole blocks

`dig` and `cell_depths` in tile.c for one cell, and `begin` for one block. Underground the closest biome is one of the caves
or the surface biome (number 0 here, `who` is -1 in C), and `contest` compares them by ranges.

`cellAt` puts all of it together: what `patch_blocks` finds out about a cell. `cellAt_spec` says that this is right, or
that the cell is left to cubiomes. -/

namespace MeasureProof

def FAR : Rat := 100000000

/-- `Target`, with what `plan_init` finds out about the biome -/
structure Target where
  plan : Plan
  biome : Nat
  /-- the cave that it is, `none` is -1 -/
  leaf : Option Nat
  /-- can there be caves at this height -/
  depth : Bool

/-- `p->leaf + 1` -/
def Target.who (t : Target) : Nat := match t.leaf with | none => 0 | some k => k + 1

/-- `p->bridge` -/
def Target.bridge (t : Target) : Bool := (Tables.bridges.find? (·.1 == t.biome)).isSome

/-- `bank` -/
def bank (w : Span) : Span := ⟨if 0 ≤ trunc w.lo then 501 else -501, if 0 ≤ trunc w.hi then 501 else -501⟩

/-- `x[D] = find_depth(t, x)` and `x[W] = bank(x[W])` -/
def withDepth (f : (Nat → Span) → Span) (x : Nat → Span) : Nat → Span := fun a => if a = D then f x else x a
def withBank (x : Nat → Span) : Nat → Span := fun a => if a = W then bank (x W) else x a

/-- the biomes that may be closer: `rivals[b][0]`, and the same without the river, `rivals[b][1]` -/
structure Rivals where
  here : Nat → Bool
  bank : Nat → Bool

/-- `dig` for one cell: its state, and whether it is still waiting (`amb`) -/
def dig (F : Floats) (t : Target) (v : Rivals) (x : Nat → Span) (y : Nat × Bool) : Nat × Bool :=
  let o := contest F x t.who v.here
  match t.leaf with
  | some _ => (if y.2 && o.win then 2 else if y.2 && o.lose then 0 else y.1, y.2 && !(o.win || o.lose))
  | none =>
    let u := contest F (withBank x) 0 v.bank
    let win := o.win && (u.win || y.1 != 1)
    let lose := o.lose || (u.lose && y.1 == 1)
    (if y.2 && lose then 0 else y.1, y.2 && !(win || lose))

/-- `need[b]`: the climate values that make a difference -/
def needs (t : Target) (v : Rivals) (a : Nat) : Bool :=
  decide (C ≤ a) || (List.range biomes).any fun j => (v.here j || v.bank j) && (sides t.who j).any (·.axis == a)

/-- `cell_depths` for the cell `c`. `s` is what it is on the surface -/
def cellDepth (F : Floats) (t : Target) (r : Views) (v : Rivals) (c : Cell) (s : Nat) : Nat :=
  let y := (List.range 4).foldl (fun y m => dig F t v (withDepth (r.stageDepth m c) fun a => if needs t v a then r.stage m a c else ⟨-FAR, FAR⟩) y)
    (match t.leaf with | some _ => (0, true) | none => (s, s == 1 || s == 2))
  if y.2 then y.1 ||| NONE else y.1

/-- what `begin` finds out about a block: the state of all of its cells, whether it is in `open` and in `deep`, and `rivals` -/
structure Begun where
  state : Option Nat
  opn : Bool
  deep : Bool
  rivals : Rivals := ⟨fun _ => false, fun _ => false⟩

/-- `begin` for one block. All climate values make a difference between two caves (`cave_axis`), so all have a range -/
def beginBlock (F : Floats) (t : Target) (r : Views) (b : Nat) : Begun :=
  let s := if t.leaf.isNone then blockState t.plan r b else none
  if t.leaf.isNone && !t.depth || s == some 0 then ⟨s, t.leaf.isNone && s.isNone, false, {here := fun _ => false, bank := fun _ => false}⟩
  else
    let x := withDepth (r.blockDepth b) fun a => r.block a b
    let o := contest F x t.who fun _ => true
    let u := contest F (withBank x) 0 fun _ => true
    let one := s == some 1
    let opn := t.leaf.isNone && s.isNone
    let win := o.win && (!t.bridge || u.win || !(opn || one))
    let lose := o.lose || (t.bridge && u.lose && one)
    if win then ⟨if t.leaf.isSome then some 2 else s, opn, false, ⟨fun _ => false, fun _ => false⟩⟩
    else if lose then ⟨some 0, false, false, ⟨fun _ => false, fun _ => false⟩⟩
    else ⟨s, opn, true, ⟨o.more, fun j => t.bridge && u.more j⟩⟩

/-- what `patch_blocks` has in `s->state` for lane `k` of a vector with the cells `c` in block `b` -/
def cellAt (F : Floats) (n : Nat) (t : Target) (r : Views) (v : Nat → Cell → Rat) (b : Nat) (c : Nat → Cell) (k : Nat) : Nat :=
  let g := beginBlock F t r b
  let s := if g.opn then lane (cellStates n t.plan r v b c) k else g.state.getD 0
  if g.deep then cellDepth F t r g.rivals (c k) s else s

/-! ## Which biome is closest -/

/-- the biome with number `i` in a climate -/
def biomeAt (np : NP) (i : Nat) : Nat := match i with | 0 => surface np | k + 1 => ((caves[k]?).map (·.biome)).getD 0

/-- is this one of the caves -/
def IsCave (b : Nat) : Prop := ∃ c ∈ caves, b = c.biome

theorem lut_no_cave : (Tables.lut.all fun x => x.all fun x => x.all fun x => x.all fun n => (List.range 7).all fun c => caves.all fun k => byte n c != k.biome) = true := by
  decide +kernel

theorem surface_no_cave (np : NP) : ¬ IsCave (surface np) := by
  rintro ⟨c, hc, h⟩
  have h0 := (show ∀ c ∈ caves, c.biome ≠ 0 by decide +kernel) c hc
  rw [surface_eq] at h
  have hb : bandOf np C < 7 := by
    have := bandOf_le np C
    have e : (edges C).length = 6 := by decide +kernel
    omega
  unfold lutAt lut at h
  generalize bandOf np C = b at *
  have z : byte 0 b = 0 := by unfold byte; simp
  have get : ∀ {α : Type} (l : List α) (i : Nat) (d : α), l.getD i d = d ∨ l.getD i d ∈ l := by
    intro α l i d
    by_cases hi : i < l.length
    · right; rw [show l.getD i d = l[i] by simp [hi]]; exact List.getElem_mem hi
    · left; simp [Nat.le_of_not_lt hi]
  have all := lut_no_cave
  rcases get Tables.lut (bandOf np T) [] with e | e
  · rw [e] at h; simp [z] at h; exact h0 h.symm
  rcases get _ (bandOf np H) [] with e1 | e1
  · rw [e1] at h; simp [z] at h; exact h0 h.symm
  rcases get _ (bandOf np E) [] with e2 | e2
  · rw [e2] at h; simp [z] at h; exact h0 h.symm
  rcases get _ (bandOf np W) 0 with e3 | e3
  · rw [e3, z] at h; exact h0 h.symm
  rw [List.all_eq_true] at all
  have all := all _ e
  rw [List.all_eq_true] at all
  have all := all _ e1
  rw [List.all_eq_true] at all
  have all := all _ e2
  rw [List.all_eq_true] at all
  have all := all _ e3
  rw [List.all_eq_true] at all
  have all := all b (List.mem_range.2 hb)
  rw [List.all_eq_true] at all
  have all := all c hc
  rw [bne_iff_ne] at all
  exact all h

theorem caves_differ : ∀ i < caves.length, ∀ j < caves.length, i ≠ j → (caves[i]?).map (·.biome) ≠ (caves[j]?).map (·.biome) := by decide +kernel

theorem crosses_no_cave {biome b : Nat} (h : crosses biome b = true) : ¬ IsCave b ∧ ¬ IsCave biome := by
  have key : ∀ p ∈ Tables.bridges, ∀ c ∈ caves, p.1 ≠ c.biome ∧ ∀ x ∈ p.2, x ≠ c.biome := by decide +kernel
  unfold crosses at h
  cases e : Tables.bridges.find? (·.1 == biome) with
  | none => rw [e] at h; cases h
  | some p =>
    rw [e] at h
    have hm := List.mem_of_find?_eq_some e
    have hp := List.find?_some e
    rw [beq_iff_eq] at hp
    have h : b ∈ p.2 := List.contains_iff_mem.1 h
    exact ⟨fun ⟨c, hc, he⟩ => (key p hm c hc).2 b h he, fun ⟨c, hc, he⟩ => (key p hm c hc).1 (hp.trans he)⟩

theorem cave_not_covers {np : NP} {n : Nat} {c : Cave} (hc : c ∈ caves) (h : isCave c n = true) : covers np n = false := by
  unfold isCave at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  have h := h.2 D (List.mem_range.2 (by decide))
  rw [mask_eq, Bool.and_eq_true, beq_iff_eq] at h
  have hd := (show ∀ c ∈ caves, c.lo D ≠ 0 ∧ c.lo D ≠ 10000 by decide +kernel) c hc
  apply Bool.eq_false_iff.2
  intro hv
  unfold covers at hv
  simp only [Bool.and_eq_true] at hv
  have hv := hv.2.2.2.2.2
  rw [mask_eq, Bool.and_eq_true, beq_iff_eq, h.2] at hv
  have := congrArg Prod.fst hv.2
  dsimp only at this
  unfold level at this
  split at this <;> omega

/-- the biome that the game finds: the surface biome or a cave, and it is the closest one -/
theorem closest_kind {np : NP} (h : Small np) :
    (climateToBiome np = surface np ∧ ∀ j < biomes, distOf np 0 ≤ distOf np j) ∨
    ∃ k < caves.length, climateToBiome np = biomeAt np (k + 1) ∧ ∀ j < biomes, distOf np (k + 1) ≤ distOf np j := by
  obtain ⟨a, n, b, e, h1, h2, h3⟩ := climateToBiome_split h
  have hn : n ∈ leafNodes := by rw [e]; simp
  have least : ∀ m ∈ leafNodes, nodeDist np n ≤ nodeDist np m := by
    intro m hm
    rw [e, List.mem_append, List.mem_cons] at hm
    rcases hm with hm | rfl | hm
    · exact Int.le_of_lt (h2 m hm)
    · exact Int.le_refl _
    · exact h3 m hm
  obtain ⟨a', n', b', e', t1, t2, t3⟩ := table_first np
  have hn' : n' ∈ leafNodes := by rw [e']; simp
  have surf : ∀ m ∈ leafNodes, covers np m = true → isSurface m = true := by
    intro m hm hc
    rcases kind hm with hk | ⟨c, hc', hk⟩
    · exact hk
    · rw [cave_not_covers hc' hk] at hc; cases hc
  have d' : nodeDist np n' = surfaceDist np := (surface_dist (surf n' hn' t2)).2.1 t2
  have all : ∀ j < biomes, nodeDist np n ≤ distOf np j := by
    intro j hj
    cases j with
    | zero => show _ ≤ surfaceDist np; rw [← d']; exact least n' hn'
    | succ k =>
      have hk : k < caves.length := by unfold biomes at hj; omega
      have hc : caves[k] ∈ caves := List.getElem_mem hk
      have := caves_there
      rw [List.all_eq_true] at this
      have := this _ hc
      rw [List.any_eq_true] at this
      obtain ⟨m, hm, hk'⟩ := this
      show _ ≤ ((caves[k]?).map (·.dist np)).getD 0
      rw [List.getElem?_eq_getElem hk]
      show _ ≤ caves[k].dist np
      rw [← (cave_dist hc hk' np).1]
      exact least m hm
  rcases kind hn with hk | ⟨c, hc, hk⟩
  · left
    obtain ⟨s1, s2, s3⟩ := surface_dist (np := np) hk
    have dn : nodeDist np n = surfaceDist np := by have := least n' hn'; omega
    have cn : covers np n = true := by
      cases hv : covers np n
      · have := s3 hv; omega
      · rfl
    refine ⟨?_, fun j hj => by have := all j hj; show surfaceDist np ≤ _; omega⟩
    rw [h1, ← t3]
    -- both are the first leaf that covers the climate
    have eq := e.symm.trans e'
    rcases List.append_eq_append_iff.1 eq with ⟨l, g1, g2⟩ | ⟨l, g1, g2⟩
    · cases l with
      | nil => rw [List.nil_append] at g2; rw [(List.cons.inj g2).1]
      | cons x l =>
        rw [List.cons_append] at g2
        have hx : n ∈ a' := by rw [g1, (List.cons.inj g2).1]; simp
        rw [t1 n hx] at cn; cases cn
    · cases l with
      | nil => rw [List.nil_append] at g2; rw [(List.cons.inj g2).1]
      | cons x l =>
        rw [List.cons_append] at g2
        have hx : n' ∈ a := by rw [g1, (List.cons.inj g2).1]; simp
        have := h2 n' hx; omega
  · right
    obtain ⟨k, hk', rfl⟩ := List.getElem_of_mem hc
    obtain ⟨d1, d2⟩ := cave_dist hc hk np
    have ek : caves[k]? = some caves[k] := List.getElem?_eq_getElem hk'
    refine ⟨k, hk', ?_, fun j hj => ?_⟩
    · rw [h1, d2]; show _ = ((caves[k]?).map (·.biome)).getD 0; rw [ek]; rfl
    · show ((caves[k]?).map (·.dist np)).getD 0 ≤ _
      rw [ek]; show caves[k].dist np ≤ _
      rw [← d1]; exact all j hj

/-- biome `i` is closer than all others, and there is one that is closer than it -/
def Wins (np : NP) (i : Nat) : Prop := ∀ j < biomes, j ≠ i → distOf np i < distOf np j
def Loses (np : NP) (i : Nat) : Prop := ∃ j < biomes, j ≠ i ∧ distOf np j < distOf np i

theorem wins_is {np : NP} (h : Small np) {i : Nat} (hi : i < biomes) (hw : Wins np i) : climateToBiome np = biomeAt np i := by
  rcases closest_kind h with ⟨h1, h2⟩ | ⟨k, hk, h1, h2⟩
  · by_cases h0 : i = 0
    · rw [h0]; exact h1
    · have := hw 0 (by unfold biomes; omega) (Ne.symm h0); have := h2 i hi; omega
  · by_cases h0 : k + 1 = i
    · rw [← h0]; exact h1
    · have := hw (k + 1) (by unfold biomes; omega) h0; have := h2 i hi; omega

theorem loses_surface {np : NP} (h : Small np) (hw : Loses np 0) : IsCave (climateToBiome np) := by
  obtain ⟨j, hj, _, h0⟩ := hw
  rcases closest_kind h with ⟨h1, h2⟩ | ⟨k, hk, h1, h2⟩
  · have := h2 j hj; omega
  · refine ⟨caves[k], List.getElem_mem hk, ?_⟩
    rw [h1]; show ((caves[k]?).map (·.biome)).getD 0 = _; rw [List.getElem?_eq_getElem hk]; rfl

theorem loses_cave {np : NP} (h : Small np) {i : Nat} (hi : i < caves.length) (hw : Loses np (i + 1)) : climateToBiome np ≠ biomeAt np (i + 1) := by
  obtain ⟨j, hj, _, h0⟩ := hw
  have ei : caves[i]? = some caves[i] := List.getElem?_eq_getElem hi
  rcases closest_kind h with ⟨h1, h2⟩ | ⟨k, hk, h1, h2⟩
  · rw [h1]
    intro h3
    apply surface_no_cave np
    refine ⟨caves[i], List.getElem_mem hi, ?_⟩
    rw [h3]; show ((caves[i]?).map (·.biome)).getD 0 = _; rw [ei]; rfl
  · rw [h1]
    have hne : k ≠ i := by intro h3; subst h3; have := h2 j hj; omega
    have := caves_differ k hk i hi hne
    show ((caves[k]?).map (·.biome)).getD 0 ≠ ((caves[i]?).map (·.biome)).getD 0
    rw [ei, List.getElem?_eq_getElem hk] at this ⊢
    simpa using this

/-! ## What a cell is -/

/-- the numbers are small enough for the calculations -/
def Fits (np : NP) : Prop := ∀ a, -1000000 ≤ np a ∧ np a ≤ 1000000

theorem Fits.small {np : NP} (h : Fits np) : Small np := by intro i; have := h i; omega

theorem Fits.bankOf {np : NP} (h : Fits np) : Fits (bankOf np) := by
  intro a; unfold MeasureProof.bankOf; split
  · split <;> omega
  · exact h a

/-- the exact state of a climate: with the biome that the game finds -/
def exactState (biome : Nat) (np : NP) : Nat := stateOf climateToBiome biome np

/-- `exact_state` in fast.c, with its own way to look up biomes -/
def askExact (t : Target) (np : NP) : Nat := stateOf (closestBiome · t.depth) t.biome np

theorem NoCaves.bankOf {np : NP} (h : NoCaves np) : NoCaves (bankOf np) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have e : MeasureProof.bankOf np (place D) = np (place D) := by unfold MeasureProof.bankOf; rw [ite_eq_right (by decide)]
  have e' : MeasureProof.bankOf np (place W) = 501 ∨ MeasureProof.bankOf np (place W) = -501 := by
    unfold MeasureProof.bankOf; rw [ite_eq_left rfl]; split
    · exact Or.inl rfl
    · exact Or.inr rfl
  unfold NoCaves
  rw [e]
  omega

theorem stateOf_congr {f g : NP → Nat} {biome : Nat} {np : NP} (h1 : f np = g np) (h2 : f (bankOf np) = g (bankOf np)) : stateOf f biome np = stateOf g biome np := by
  unfold stateOf; rw [h1, h2]

/-- what is left to cubiomes is right, wherever it is used -/
theorem askExact_eq {t : Target} {np : NP} (hf : Fits np) (h : t.depth = false → NoCaves np) : askExact t np = exactState t.biome np := by
  unfold askExact exactState
  cases hd : t.depth
  · exact stateOf_congr (no_caves hf.small (h hd)) (no_caves hf.bankOf.small (h hd).bankOf)
  · exact stateOf_congr (closest_eq hf.small) (closest_eq hf.bankOf.small)

theorem noCaves_wins {np : NP} (h : NoCaves np) : Wins np 0 := by
  intro j hj h0
  cases j with
  | zero => exact absurd rfl h0
  | succ k =>
    have hk : k < caves.length := by unfold biomes at hj; omega
    have := surface_wins h _ (List.getElem_mem hk)
    show _ < ((caves[k]?).map (·.dist np)).getD 0
    rw [List.getElem?_eq_getElem hk]; exact this

/-- the surface doesn't depend on the depth -/
theorem surface_depth (biome : Nat) (w : Nat → Rat) (d : Int) : stateOf surface biome (npOf w 0) = stateOf surface biome (npOf w d) := by
  have key : ∀ np np' : NP, (∀ a < 5, np (place a) = np' (place a)) → surface np = surface np' := by
    intro np np' h
    rw [surface_eq, surface_eq]
    exact lutAt_congr fun a ha => by unfold bandOf; rw [h a ha]
  have hp : ∀ a < 5, npOf w 0 (place a) = npOf w d (place a) := fun a ha => by rw [npOf_place w 0 ha, npOf_place w d ha]
  have e := key _ _ hp
  have e' := key (bankOf (npOf w 0)) (bankOf (npOf w d)) fun a ha => by
    unfold bankOf; rw [hp W (by decide), hp a ha]
  unfold stateOf
  rw [e, e', hp W (by decide)]

/-- how the exact state comes from the one on the surface -/
theorem state_cases {biome : Nat} {np : NP} (hf : Fits np) (hb : ¬ IsCave biome) :
    (stateOf surface biome np = 0 → exactState biome np = 0) ∧
    (Loses np 0 → exactState biome np = 0) ∧
    (stateOf surface biome np = 1 → Loses (bankOf np) 0 → exactState biome np = 0) ∧
    (Wins np 0 → (stateOf surface biome np = 1 → Wins (bankOf np) 0) → exactState biome np = stateOf surface biome np) := by
  have k1 : climateToBiome np = surface np ∨ IsCave (climateToBiome np) := by
    rcases closest_kind hf.small with ⟨h, _⟩ | ⟨k, hk, h, _⟩
    · exact Or.inl h
    · refine Or.inr ⟨caves[k], List.getElem_mem hk, ?_⟩
      rw [h]; show ((caves[k]?).map (·.biome)).getD 0 = _; rw [List.getElem?_eq_getElem hk]; rfl
  have k2 : climateToBiome (bankOf np) = surface (bankOf np) ∨ IsCave (climateToBiome (bankOf np)) := by
    rcases closest_kind hf.bankOf.small with ⟨h, _⟩ | ⟨k, hk, h, _⟩
    · exact Or.inl h
    · refine Or.inr ⟨caves[k], List.getElem_mem hk, ?_⟩
      rw [h]; show ((caves[k]?).map (·.biome)).getD 0 = _; rw [List.getElem?_eq_getElem hk]; rfl
  -- a cave is never the biome or one of its rivers
  have cave : IsCave (climateToBiome np) → exactState biome np = 0 := by
    intro h
    have h1 : climateToBiome np ≠ biome := fun e => hb (e ▸ h)
    have h2 : crosses biome (climateToBiome np) = false := Bool.eq_false_iff.2 fun e => (crosses_no_cave e).1 h
    unfold exactState stateOf
    rw [ite_eq_right h1, h2]; simp
  have bankCave : IsCave (climateToBiome (bankOf np)) → climateToBiome np = surface np → surface np ≠ biome → exactState biome np = 0 := by
    intro h h1 h2
    have h3 : climateToBiome (bankOf np) ≠ biome := fun e => hb (e ▸ h)
    unfold exactState stateOf
    rw [h1, ite_eq_right h2, ite_eq_right h3]; split <;> rfl
  refine ⟨fun h => ?_, fun h => cave (loses_surface hf.small h), fun h h' => ?_, fun h h' => ?_⟩
  · rcases k1 with k1 | k1
    · have h2 : surface np ≠ biome := by intro e; unfold stateOf at h; rw [ite_eq_left e] at h; cases h
      rcases k2 with k2 | k2
      · unfold exactState; rw [stateOf_congr k1 k2]; exact h
      · exact bankCave k2 k1 h2
    · exact cave k1
  · rcases k1 with k1 | k1
    · have h2 : surface np ≠ biome := by intro e; unfold stateOf at h; rw [ite_eq_left e] at h; cases h
      exact bankCave (loses_surface hf.bankOf.small h') k1 h2
    · exact cave k1
  · have w1 : climateToBiome np = surface np := wins_is hf.small (by unfold biomes; omega) h
    by_cases h1 : stateOf surface biome np = 1
    · exact stateOf_congr w1 (wins_is hf.bankOf.small (by unfold biomes; omega) (h' h1))
    · rcases k2 with k2 | k2
      · exact stateOf_congr w1 k2
      · by_cases h2 : surface np = biome
        · unfold exactState stateOf; rw [w1, ite_eq_left h2, ite_eq_left h2]
        · rw [bankCave k2 w1 h2]
          unfold stateOf at h1 ⊢
          rw [ite_eq_right h2] at h1 ⊢
          split
          · rfl
          · rename_i h3; rw [ite_eq_right h3] at h1
            split
            · rename_i h4; rw [ite_eq_left h4] at h1; exact absurd rfl h1
            · rfl

/-! ## The comparison for a cell -/

theorem has_hasInt {x : Span} {y : Rat} (h : x.has y) : x.hasInt (trunc y) := ⟨trunc_mono h.1, trunc_mono h.2⟩

theorem bank_hasInt {x : Span} {n : Int} (h : x.hasInt n) : (bank x).hasInt (if n ≥ 0 then 501 else -501) := by
  obtain ⟨h1, h2⟩ := h
  have e1 : trunc (501 : Rat) = 501 := trunc_int 501
  have e2 : trunc (-501 : Rat) = -501 := trunc_int (-501)
  unfold bank Span.hasInt
  dsimp only
  constructor <;> repeat' split
  all_goals first | rw [e1] | rw [e2]
  all_goals omega

/-- the climate values are floats that aren't too large, and the depth isn't either -/
structure Values (F : Floats) (w : Nat → Rat) (d : Int) : Prop where
  is : ∀ a < 5, F.is (w a)
  small : ∀ a < 5, -1000000 ≤ w a ∧ w a ≤ 1000000
  depth : -1000000 ≤ d ∧ d ≤ 1000000

theorem Values.fits {F : Floats} {w : Nat → Rat} {d : Int} (h : Values F w d) : Fits (npOf w d) := by
  have t : ∀ a < 5, -1000000 ≤ trunc (w a) ∧ trunc (w a) ≤ 1000000 := by
    intro a ha
    have := trunc_mono (h.small a ha).1; have := trunc_mono (h.small a ha).2
    have e1 : trunc (1000000 : Rat) = 1000000 := trunc_int 1000000
    have e2 : trunc (-1000000 : Rat) = -1000000 := trunc_int (-1000000)
    omega
  intro i
  unfold npOf
  split
  · exact h.depth
  · split
    · exact t W (by decide)
    · split
      · rename_i h1; exact t i (by omega)
      · omega

variable {F : Floats} {t : Target} {r : Views} {f : (Nat → Span) → Span} {w : Nat → Rat} {d : Int}

/-- what `contest` says about biome `i` with ranges that have the climate values in them -/
def Right (np : NP) (i : Nat) (against : Nat → Bool) (o : Outcome) : Prop :=
  (o.win = true → ∀ j < biomes, against j = true → j ≠ i → distOf np i < distOf np j) ∧
  (o.lose = true → Loses np i) ∧
  ∀ j < biomes, against j = true → o.more j = false → j ≠ i → distOf np i < distOf np j

theorem contest_here (hv : Values F w d) {x : Nat → Span} (hx : ∀ a < 5, (x a).has (w a)) (hd : (f x).hasInt d) {i : Nat} (hi : i < biomes)
    (against : Nat → Bool) : Right (npOf w d) i against (contest F (withDepth f x) i against) := by
  refine contest_spec F hi against hv.fits hd fun j _ _ _ s hs => ?_
  have ha : s.axis < 5 := by
    unfold sides at hs
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hs
    exact List.mem_range.1 (List.mem_filter.1 ha).1
  unfold withDepth
  rw [ite_eq_right (by unfold D; omega), npOf_place w d ha]
  exact has_hasInt (hx _ ha)

theorem contest_bank (hv : Values F w d) {x : Nat → Span} (hx : ∀ a < 5, (x a).has (w a)) (hd : (f x).hasInt d)
    (against : Nat → Bool) : Right (bankOf (npOf w d)) 0 against (contest F (withBank (withDepth f x)) 0 against) := by
  have hD : (withBank (withDepth f x) D).hasInt (bankOf (npOf w d) (place D)) := by
    unfold withBank withDepth bankOf; rw [ite_eq_right (by decide), ite_eq_left rfl, ite_eq_right (by decide)]; exact hd
  refine contest_spec F (by unfold biomes; omega) against hv.fits.bankOf hD fun j _ _ _ s hs => ?_
  have ha : s.axis < 5 := by
    unfold sides at hs
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hs
    exact List.mem_range.1 (List.mem_filter.1 ha).1
  have hn := has_hasInt (hx _ ha)
  rw [← npOf_place w d ha] at hn
  generalize s.axis = a at *
  unfold withBank withDepth bankOf
  by_cases h : a = W
  · subst h
    rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (by decide)]
    exact bank_hasInt hn
  · rw [ite_eq_right h, ite_eq_right (by unfold D; omega), ite_eq_right]
    · exact hn
    · unfold place W D at *; repeat' split
      all_goals omega

/-! ## Deep cells -/

/-- the biome of a target is a cave or not, and `leaf` says so -/
def Target.Leaf (t : Target) : Prop := match t.leaf with
  | none => ¬ IsCave t.biome
  | some k => ∃ h : k < caves.length, t.biome = caves[k].biome

/-- the ones that aren't in `rivals` are further away, for the cell and for what would be there without the river -/
structure Rivals.Ok (v : Rivals) (t : Target) (np : NP) : Prop where
  here : ∀ j < biomes, v.here j = false → j ≠ t.who → distOf np t.who < distOf np j
  bank : t.leaf = none → stateOf surface t.biome np = 1 → ∀ j < biomes, v.bank j = false → j ≠ 0 → distOf (bankOf np) 0 < distOf (bankOf np) j

/-- what a cell has while it waits: its state on the surface, and nothing for a cave biome -/
def startOf (t : Target) (np : NP) : Nat := if t.leaf.isSome then 0 else stateOf surface t.biome np

def Waits (t : Target) (np : NP) (y : Nat × Bool) : Prop :=
  (y.2 = true ∧ y.1 = startOf t np) ∨ (y.2 = false ∧ (y.1 = exactState t.biome np ∨ y.1 = NONE))

theorem who_lt (ht : t.Leaf) : t.who < biomes := by
  unfold Target.Leaf at ht; unfold Target.who biomes
  cases h : t.leaf with
  | none => dsimp only; omega
  | some k => rw [h] at ht; obtain ⟨hk, _⟩ := ht; dsimp only; omega

theorem cave_exact {np : NP} (hf : Fits np) (ht : t.Leaf) {k : Nat} (hk : t.leaf = some k) :
    (Wins np t.who → exactState t.biome np = 2) ∧ (Loses np t.who → exactState t.biome np = 0) := by
  have hi := who_lt ht
  unfold Target.Leaf at ht; unfold Target.who at *
  rw [hk] at ht hi ⊢
  obtain ⟨hk', hb⟩ := ht
  have e : biomeAt np (k + 1) = t.biome := by
    show ((caves[k]?).map (·.biome)).getD 0 = _; rw [List.getElem?_eq_getElem hk', hb]; rfl
  dsimp only at hi ⊢
  constructor
  · intro h; unfold exactState stateOf; rw [ite_eq_left ((wins_is hf.small hi h).trans e)]
  · intro h
    have h1 := loses_cave hf.small hk' h
    rw [e] at h1
    have h2 : crosses t.biome (climateToBiome np) = false :=
      Bool.eq_false_iff.2 fun e => (crosses_no_cave e).2 ⟨_, List.getElem_mem hk', hb⟩
    unfold exactState stateOf; rw [ite_eq_right h1, h2]; simp

theorem dig_spec (hv : Values F w d) (ht : t.Leaf) {v : Rivals} (hr : v.Ok t (npOf w d)) {x : Nat → Span} (hx : ∀ a < 5, (x a).has (w a))
    (hd : (f x).hasInt d) {y : Nat × Bool} (h : Waits t (npOf w d) y) : Waits t (npOf w d) (dig F t v (withDepth f x) y) := by
  have hi := who_lt ht
  obtain ⟨o1, o2, _⟩ := contest_here hv hx hd hi v.here
  obtain ⟨u1, u2, _⟩ := contest_bank hv hx hd v.bank
  -- those that aren't in rivals are further away anyway
  have wins : (contest F (withDepth f x) t.who v.here).win = true → Wins (npOf w d) t.who := by
    intro h1 j hj hne
    cases h2 : v.here j
    · exact hr.here j hj h2 hne
    · exact o1 h1 j hj h2 hne
  unfold dig
  dsimp only
  generalize contest F (withDepth f x) t.who v.here = o at *
  cases hl : t.leaf with
  | some k =>
    dsimp only
    obtain ⟨c1, c2⟩ := cave_exact hv.fits ht hl
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1]
      cases hw : o.win
      · cases hlo : o.lose
        · left; exact ⟨rfl, by simpa using h2⟩
        · right; exact ⟨rfl, Or.inl (by simpa using (c2 (o2 hlo)).symm)⟩
      · right; exact ⟨rfl, Or.inl (by simpa using (c1 (wins hw)).symm)⟩
    · rw [h1]; right; exact ⟨rfl, by simpa using h2⟩
  | none =>
    dsimp only
    have hb : ¬ IsCave t.biome := by unfold Target.Leaf at ht; rw [hl] at ht; exact ht
    have hw0 : t.who = 0 := by unfold Target.who; rw [hl]
    rw [hw0] at o2 wins
    obtain ⟨_, s2, s3, s4⟩ := state_cases hv.fits hb
    have bankWins : (contest F (withBank (withDepth f x)) 0 v.bank).win = true → stateOf surface t.biome (npOf w d) = 1 → Wins (bankOf (npOf w d)) 0 := by
      intro h1 h0 j hj hne
      cases h2 : v.bank j
      · exact hr.bank hl h0 j hj h2 hne
      · exact u1 h1 j hj h2 hne
    generalize contest F (withBank (withDepth f x)) 0 v.bank = u at *
    have hs : startOf t (npOf w d) = stateOf surface t.biome (npOf w d) := by unfold startOf; rw [hl]; rfl
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, hs]
      by_cases hlo : (o.lose || (u.lose && stateOf surface t.biome (npOf w d) == 1)) = true
      · rw [hlo]
        right
        refine ⟨by simp, Or.inl ?_⟩
        show 0 = _
        rw [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hlo
        rcases hlo with hlo | hlo
        · exact (s2 (o2 hlo)).symm
        · exact (s3 hlo.2 (u2 hlo.1)).symm
      · rw [Bool.eq_false_iff.2 hlo]
        by_cases hw : (o.win && (u.win || stateOf surface t.biome (npOf w d) != 1)) = true
        · rw [hw]
          right
          refine ⟨rfl, Or.inl ?_⟩
          show stateOf surface t.biome (npOf w d) = _
          rw [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne] at hw
          exact (s4 (wins hw.1) fun h0 => bankWins (hw.2.resolve_right fun h => h h0) h0).symm
        · rw [Bool.eq_false_iff.2 hw]
          left; exact ⟨rfl, by rw [hs]; rfl⟩
    · rw [h1]; right; exact ⟨rfl, by simpa using h2⟩

theorem stateOf_le (f : NP → Nat) (biome : Nat) (np : NP) : stateOf f biome np = 0 ∨ stateOf f biome np = 1 ∨ stateOf f biome np = 2 := by
  unfold stateOf; repeat' split
  all_goals decide

/-- `cell_depths` finds the exact state or leaves it to cubiomes -/
theorem cellDepth_spec (hv : Values F w d) (ht : t.Leaf) {v : Rivals} (hr : v.Ok t (npOf w d)) {c : Cell}
    (hx : ∀ m < 4, ∀ a < 5, (r.stage m a c).has (w a)) (hd : ∀ m < 4, ∀ x : Nat → Span, (∀ a < 5, (x a).has (w a)) → (r.stageDepth m c x).hasInt d)
    {s : Nat} (hs : t.leaf = none → s = stateOf surface t.biome (npOf w d) ∨ s = NONE) :
    cellDepth F t r v c s = exactState t.biome (npOf w d) ∨ cellDepth F t r v c s = NONE := by
  have loop : ∀ (l : List Nat), (∀ m ∈ l, m < 4) → ∀ (y : Nat × Bool), Waits t (npOf w d) y →
      Waits t (npOf w d) (l.foldl (fun y m => dig F t v (withDepth (r.stageDepth m c) fun a => if needs t v a then r.stage m a c else ⟨-FAR, FAR⟩) y) y) := by
    intro l
    induction l with
    | nil => exact fun _ _ h => h
    | cons m l ih =>
      intro hl y h
      have hm := hl m List.mem_cons_self
      rw [List.foldl_cons]
      have hx' : ∀ a < 5, (if needs t v a then r.stage m a c else ⟨-FAR, FAR⟩ : Span).has (w a) := by
        intro a ha
        split
        · exact hx m hm a ha
        · have := hv.small a ha
          unfold Span.has FAR; dsimp only; grind
      exact ih (fun m hm => hl m (List.mem_cons_of_mem _ hm)) _ (dig_spec hv ht hr hx' (hd m hm _ hx') h)
  have start : Waits t (npOf w d) (match t.leaf with | some _ => (0, true) | none => (s, s == 1 || s == 2)) := by
    cases hl : t.leaf with
    | some k => left; exact ⟨rfl, by unfold startOf; rw [hl]; rfl⟩
    | none =>
      have hb : ¬ IsCave t.biome := by unfold Target.Leaf at ht; rw [hl] at ht; exact ht
      dsimp only
      have hs0 : startOf t (npOf w d) = stateOf surface t.biome (npOf w d) := by unfold startOf; rw [hl]; rfl
      rcases hs hl with h | h
      · rcases stateOf_le surface t.biome (npOf w d) with h0 | h0 | h0
        · right; rw [h, h0]; exact ⟨rfl, Or.inl ((state_cases hv.fits hb).1 h0).symm⟩
        · left; rw [h, h0]; exact ⟨rfl, by rw [hs0, h0]⟩
        · left; rw [h, h0]; exact ⟨rfl, by rw [hs0, h0]⟩
      · right; rw [h]; exact ⟨rfl, Or.inr rfl⟩
  have := loop (List.range 4) (fun _ => List.mem_range.1) _ start
  unfold cellDepth
  dsimp only
  generalize (List.range 4).foldl _ _ = y at this
  rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · right
    rw [h1, h2]
    show startOf t (npOf w d) ||| NONE = NONE
    have : startOf t (npOf w d) = 0 ∨ startOf t (npOf w d) = 1 ∨ startOf t (npOf w d) = 2 := by
      unfold startOf; split
      · exact Or.inl rfl
      · exact stateOf_le _ _ _
    rcases this with h | h | h <;> rw [h] <;> rfl
  · rw [h1]; exact h2

/-! ## Whole blocks -/

/-- what `begin` finds out about a block is right for a cell in it -/
def Begun.Right (g : Begun) (t : Target) (np : NP) : Prop :=
  (g.deep = false → if g.opn then exactState t.biome np = stateOf surface t.biome np else g.state = some (exactState t.biome np)) ∧
  (g.deep = true → g.rivals.Ok t np ∧ (t.leaf = none → g.opn = false → g.state = some (stateOf surface t.biome np))) ∧
  (g.opn = true → t.leaf = none)

theorem beginBlock_spec (hp : t.leaf = none → PlanOk F t.plan fun w => stateOf surface t.biome (npOf w 0)) (hv : Values F w d) (ht : t.Leaf)
    (hn : t.depth = false → NoCaves (npOf w d)) {b : Nat} (hb : InBlock r b w)
    (hd : ∀ x : Nat → Span, (∀ a < 5, (x a).has (w a)) → (r.blockDepth b x).hasInt d) : (beginBlock F t r b).Right t (npOf w d) := by
  have hi := who_lt ht
  -- the state of the whole block
  have hs : ∀ s, (if t.leaf.isNone then blockState t.plan r b else none) = some s → t.leaf = none ∧ s = stateOf surface t.biome (npOf w d) := by
    intro s h
    cases hl : t.leaf with
    | none =>
      rw [hl] at h
      exact ⟨rfl, by rw [← surface_depth t.biome w d]; exact (blockState_spec (hp hl) hv.is hb h).symm⟩
    | some k => rw [hl] at h; cases h
  obtain ⟨o1, o2, o3⟩ := contest_here (i := t.who) hv hb (hd _ hb) hi fun _ => true
  obtain ⟨u1, u2, u3⟩ := contest_bank hv hb (hd _ hb) fun _ => true
  unfold beginBlock
  dsimp only
  generalize (if t.leaf.isNone then blockState t.plan r b else none) = s at *
  generalize contest F (withDepth (r.blockDepth b) fun a => r.block a b) t.who (fun _ => true) = o at *
  generalize contest F (withBank (withDepth (r.blockDepth b) fun a => r.block a b)) 0 (fun _ => true) = u at *
  have wins : o.win = true → Wins (npOf w d) t.who := fun h j hj hne => o1 h j hj rfl hne
  have bankWins : u.win = true → Wins (bankOf (npOf w d)) 0 := fun h j hj hne => u1 h j hj rfl hne
  have bridges : stateOf surface t.biome (npOf w d) = 1 → t.bridge = true := by
    intro h
    unfold stateOf at h
    repeat' split at h
    all_goals try cases h
    rename_i h1 h2 _
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, Bool.not_eq_false'] at h2
    have h2 := h2.1.1
    unfold crosses at h2
    unfold Target.bridge
    cases e : Tables.bridges.find? (·.1 == t.biome) with
    | none => rw [e] at h2; cases h2
    | some p => rfl
  cases hl : t.leaf with
  | some k =>
    have hsn : s = none := by
      cases s with
      | none => rfl
      | some s => rw [hl] at hs; cases (hs s rfl).1
    subst hsn
    obtain ⟨c1, c2⟩ := cave_exact hv.fits ht hl
    simp only [Option.isNone_some, Bool.false_and, Bool.false_or, Option.isSome_some, reduceCtorEq, beq_iff_eq, ite_false, ite_true]
    have e1 : ((none : Option Nat) == some 1) = false := rfl
    simp only [e1, Bool.not_false, Bool.or_true, Bool.and_true, Bool.and_false, Bool.or_false]
    split
    · rename_i h; exact ⟨fun _ => by simpa using (c1 (wins h)).symm, by simp, by simp⟩
    · split
      · rename_i h; exact ⟨fun _ => by simpa using (c2 (o2 h)).symm, by simp, by simp⟩
      · exact ⟨by simp, fun _ => ⟨⟨fun j hj h hne => o3 j hj rfl h hne, by simp [hl]⟩, by simp [hl]⟩, by simp⟩
  | none =>
    have hbi : ¬ IsCave t.biome := by unfold Target.Leaf at ht; rw [hl] at ht; exact ht
    have hw0 : t.who = 0 := by unfold Target.who; rw [hl]
    rw [hw0] at o2 o3 wins
    obtain ⟨s1, s2, s3, s4⟩ := state_cases hv.fits hbi
    simp only [Option.isNone_none, Bool.true_and, Option.isSome_none]
    by_cases h0 : (!t.depth || s == some 0) = true
    · rw [ite_eq_left h0]
      refine ⟨fun _ => ?_, by simp, fun _ => hl⟩
      have eq : exactState t.biome (npOf w d) = stateOf surface t.biome (npOf w d) := by
        rw [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h0
        rcases h0 with h0 | h0
        · exact s4 (noCaves_wins (hn h0)) fun _ => noCaves_wins (hn h0).bankOf
        · have := (hs 0 h0).2
          rw [← this]; exact s1 this.symm
      cases hs' : s with
      | none => simpa using eq
      | some s' => have := (hs s' hs').2; simp [eq, this]
    · rw [ite_eq_right h0]
      split
      · rename_i h
        rw [Bool.and_eq_true] at h
        refine ⟨fun _ => ?_, by simp, fun _ => hl⟩
        -- nothing else is closer, so it is what it is on the surface
        have eq : exactState t.biome (npOf w d) = stateOf surface t.biome (npOf w d) := by
          refine s4 (wins h.1) fun h1 => bankWins ?_
          have h2 := h.2
          rw [bridges h1] at h2
          cases hs' : s with
          | none => rw [hs'] at h2; simpa using h2
          | some s' => have := (hs s' hs').2; rw [hs', this, h1] at h2; simpa using h2
        cases hs' : s with
        | none => simpa using eq
        | some s' => have := (hs s' hs').2; simp [eq, this]
      · split
        · rename_i h
          refine ⟨fun _ => ?_, by simp, by simp⟩
          rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq] at h
          rcases h with h | h
          · simpa using (s2 (o2 h)).symm
          · simpa using (s3 (hs 1 h.2).2.symm (u2 h.1.2)).symm
        · refine ⟨by simp, fun _ => ⟨⟨?_, ?_⟩, ?_⟩, fun _ => hl⟩
          · rw [hw0]; exact fun j hj h hne => o3 j hj rfl h hne
          · intro _ h1 j hj h hne
            dsimp only at h
            rw [bridges h1, Bool.true_and] at h
            exact u3 j hj rfl h hne
          · intro _ h1
            cases hs' : s with
            | none => rw [hs'] at h1; cases h1
            | some s' => have := (hs s' hs').2; simp [this]

/-- **What `patch_blocks` finds out about a cell is its exact state, or it is `NONE` and cubiomes is asked.** -/
theorem cellAt_spec (hp : t.leaf = none → PlanOk F t.plan fun w => stateOf surface t.biome (npOf w 0)) (ht : t.Leaf)
    {v : Nat → Cell → Rat} {dep : Cell → Int} (hr : r.Sound v dep) {n : Nat} {b : Nat} {c : Nat → Cell} {k : Nat} (hk : k < n) (hc : (c k).InTile) (hb : (c k).block = b)
    (hv : Values F (fun a => v a (c k)) (dep (c k))) (hn : t.depth = false → NoCaves (npOf (fun a => v a (c k)) (dep (c k)))) :
    cellAt F n t r v b c k = exactState t.biome (npOf (fun a => v a (c k)) (dep (c k))) ∨ cellAt F n t r v b c k = NONE := by
  have hin : InBlock r b fun a => v a (c k) := fun a ha => by rw [← hb]; exact hr.block a ha (c k) hc
  have hd := fun x h => hr.blockDepth x (c k) hc h
  rw [hb] at hd
  obtain ⟨g1, g2, g3⟩ := beginBlock_spec hp hv ht hn hin hd
  unfold cellAt
  dsimp only
  generalize beginBlock F t r b = g at *
  have surf : g.opn = true → lane (cellStates n t.plan r v b c) k = stateOf surface t.biome (npOf (fun a => v a (c k)) (dep (c k))) ∨ lane (cellStates n t.plan r v b c) k = NONE := by
    intro h
    rw [← surface_depth t.biome _ (dep (c k))]
    exact cellStates_spec (hp (g3 h)) hr hk hc hb hv.is
  cases h1 : g.deep
  · have g1 := g1 h1
    rw [ite_eq_right (by simp)]
    cases h2 : g.opn
    · rw [h2, ite_eq_right (by simp)] at g1
      left; rw [ite_eq_right (by simp), g1]; rfl
    · rw [h2, ite_eq_left rfl] at g1
      rw [ite_eq_left rfl, g1]; exact surf h2
  · obtain ⟨g4, g5⟩ := g2 h1
    rw [ite_eq_left rfl]
    refine cellDepth_spec hv ht g4 (fun m hm a ha => hr.stage m hm a ha (c k) hc) (fun m hm x h => hr.stageDepth m hm x (c k) hc h) fun hl => ?_
    cases h2 : g.opn
    · rw [ite_eq_right (by simp), g5 hl h2]; exact Or.inl rfl
    · rw [ite_eq_left rfl]; exact surf h2

end MeasureProof
