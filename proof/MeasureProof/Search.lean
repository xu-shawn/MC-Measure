import MeasureProof.Tree

/-! # What the search in the tree returns

`search_spec`: the first one of the leaves at the smallest distance. -/

namespace MeasureProof

/-- one step of looking for the closest: keeps the first one -/
def closer (np : NP) (best : Nat × Int) (l : Nat) : Nat × Int :=
  if npDist np l < best.2 then (l, npDist np l) else best

theorem out_nonneg (v lo hi : Int) : 0 ≤ out v lo hi := by
  unfold out; repeat' split
  all_goals omega

theorem param_le (i : Nat) : (param i).1 ≤ (param i).2 := by
  have h : ∀ p ∈ Tables.param, p.1 ≤ p.2 := by decide +kernel
  unfold param
  rw [List.getD_eq_getElem?_getD]
  cases h1 : Tables.param[i]? with
  | none => exact Int.le_refl _
  | some p => exact h p (List.mem_of_getElem? h1)

theorem out_mono {v lo hi lo' hi' : Int} (h1 : lo' ≤ lo) (h2 : hi ≤ hi') (h3 : lo ≤ hi) : out v lo' hi' ≤ out v lo hi := by
  unfold out; repeat' split
  all_goals omega

theorem square_mono {a b : Int} (h0 : 0 ≤ a) (h : a ≤ b) : a * a ≤ b * b := Int.mul_le_mul h h h0 (Int.le_trans h0 h)

theorem npDist_mono (np : NP) {a b : Nat} (h : inside b a = true) : npDist np a ≤ npDist np b := by
  unfold inside at h
  rw [List.all_eq_true] at h
  have hi : ∀ i, i < 6 → out (np i) (box a i).1 (box a i).2 * out (np i) (box a i).1 (box a i).2 ≤
      out (np i) (box b i).1 (box b i).2 * out (np i) (box b i).1 (box b i).2 := by
    intro i hi
    have := h i (List.mem_range.2 hi)
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at this
    exact square_mono (out_nonneg _ _ _) (out_mono this.1 this.2 (param_le _))
  have h0 := hi 0 (by omega); have h1 := hi 1 (by omega); have h2 := hi 2 (by omega)
  have h3 := hi 3 (by omega); have h4 := hi 4 (by omega); have h5 := hi 5 (by omega)
  unfold npDist
  dsimp only
  omega

/-- so a node is at most as far away as every leaf below it -/
theorem leaves_ge (np : NP) : ∀ (steps : List Nat) (first : Bool) (idx : Nat),
    nested steps first idx = true → nested.fits steps first idx = true → ∀ l ∈ leavesOf steps first idx, npDist np idx ≤ npDist np l
  | [], _, _, h, _ => by simp [nested] at h
  | s :: rest, first, idx, h, h' => by
    intro l hl
    unfold nested at h
    unfold nested.fits at h'
    unfold leavesOf at hl
    split at h
    · rename_i hc; rw [ite_eq_left hc] at hl; rw [List.mem_singleton.1 hl]; exact Int.le_refl _
    · rename_i hc
      rw [ite_eq_right hc] at hl h'
      split at h
      · rename_i hc; rw [ite_eq_left hc] at hl h'; exact leaves_ge np rest false idx h h' l hl
      · rename_i hc
        rw [ite_eq_right hc] at hl h'
        rw [List.all_eq_true] at h h'
        obtain ⟨c, hc, hl⟩ := List.mem_flatMap.1 hl
        have h1 := h c hc
        rw [Bool.and_eq_true] at h1
        exact Int.le_trans (npDist_mono np (h' c hc)) (leaves_ge np rest true c h1.1 h1.2 l hl)

/-- `ds` is the distance of the leaf `alt`, or nothing is that far away -/
def Good (np : NP) (best : Nat × Int) : Prop := best.2 = npDist np best.1 ∨ ∀ l, npDist np l < best.2

/-- the closest of some leaves and `best` -/
def closest (np : NP) (best : Nat × Int) (l : List Nat) : Nat × Int := l.foldl (closer np) best

theorem closest_le (np : NP) : ∀ (l : List Nat) (best : Nat × Int),
    (closest np best l).2 ≤ best.2 ∧ (∀ x ∈ l, (closest np best l).2 ≤ npDist np x) ∧
    (closest np best l = best ∨ (closest np best l).2 = npDist np (closest np best l).1 ∧ (closest np best l).1 ∈ l ∧ (closest np best l).2 < best.2)
  | [], best => ⟨Int.le_refl _, by simp, Or.inl rfl⟩
  | x :: l, best => by
    have ih := closest_le np l (closer np best x)
    have hs : (closer np best x).2 ≤ best.2 ∧ (closer np best x).2 ≤ npDist np x ∧
        (closer np best x = best ∨ closer np best x = (x, npDist np x) ∧ npDist np x < best.2) := by
      unfold closer; split
      · exact ⟨by omega, by simp, Or.inr ⟨rfl, by assumption⟩⟩
      · exact ⟨by omega, by omega, Or.inl rfl⟩
    show (closest np (closer np best x) l).2 ≤ best.2 ∧ (∀ y ∈ x :: l, (closest np (closer np best x) l).2 ≤ npDist np y) ∧
      (closest np (closer np best x) l = best ∨ (closest np (closer np best x) l).2 = npDist np (closest np (closer np best x) l).1 ∧
        (closest np (closer np best x) l).1 ∈ x :: l ∧ (closest np (closer np best x) l).2 < best.2)
    refine ⟨by omega, fun y hy => ?_, ?_⟩
    · rcases List.mem_cons.1 hy with rfl | hy
      · omega
      · exact ih.2.1 y hy
    · rcases ih.2.2 with h | ⟨h1, h2, h3⟩
      · rw [h]
        rcases hs.2.2 with h4 | ⟨h4, h5⟩
        · exact Or.inl h4
        · right; rw [h4]; exact ⟨rfl, List.mem_cons_self, h5⟩
      · right
        exact ⟨h1, List.mem_cons_of_mem _ h2, Int.lt_of_lt_of_le h3 hs.1⟩

theorem closest_append (np : NP) (best : Nat × Int) (a b : List Nat) : closest np best (a ++ b) = closest np (closest np best a) b := by
  unfold closest; rw [List.foldl_append]

theorem closest_good {np : NP} {best : Nat × Int} (l : List Nat) (h : Good np best) : Good np (closest np best l) := by
  rcases (closest_le np l best).2.2 with h1 | h1
  · rw [h1]; exact h
  · exact Or.inl h1.1

/-- The body of the loop over the children: it finds the closest of the leaves below that child too -/
theorem search_child {np : NP} {rest : List Nat} {c : Nat} {best : Nat × Int} (hg : Good np best)
    (hn : nested rest true c = true) (hf : nested.fits rest true c = true)
    (ih : (leavesOf rest true c = [c] ∧ search np rest true c best.1 best.2 = c) ∨
      (search np rest true c best.1 best.2 = (closest np best (leavesOf rest true c)).1 ∧ leavesOf rest true c ≠ [])) :
    (if npDist np c < best.2 then
      (if (if c = search np rest true c best.1 best.2 then npDist np c else npDist np (search np rest true c best.1 best.2)) < best.2 then
        (search np rest true c best.1 best.2, if c = search np rest true c best.1 best.2 then npDist np c else npDist np (search np rest true c best.1 best.2))
      else best)
    else best) = closest np best (leavesOf rest true c) := by
  have hd : ∀ x, (if c = x then npDist np c else npDist np x) = npDist np x := by intro x; split <;> simp_all
  rw [hd]
  by_cases h1 : npDist np c < best.2
  · rw [ite_eq_left h1]
    rcases ih with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · rw [h2, h3, ite_eq_left h1]
      show _ = closer np best c
      unfold closer; rw [ite_eq_left h1]
    · rw [h2]
      have h4 := closest_le np (leavesOf rest true c) best
      rcases h4.2.2 with h5 | ⟨h5, h6, h7⟩
      · rw [h5]
        rcases hg with h6 | h6
        · rw [← h6, ite_eq_right (Int.lt_irrefl _)]
        · obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ h3
          have := h4.2.1 x hx
          rw [h5] at this
          have := h6 x
          omega
      · rw [← h5, ite_eq_left h7]
  · rw [ite_eq_right h1]
    have h2 := leaves_ge np rest true c hn hf
    rcases (closest_le np (leavesOf rest true c) best).2.2 with h3 | ⟨h3, h4, h5⟩
    · exact h3.symm
    · have := h2 _ h4; omega

theorem children_ne (inner step : Nat) : children inner step ≠ [] := by unfold children; simp

theorem search_spec (np : NP) : ∀ (steps : List Nat) (first : Bool) (idx : Nat) (best : Nat × Int),
    Good np best → nested steps first idx = true →
    (leavesOf steps first idx = [idx] ∧ search np steps first idx best.1 best.2 = idx) ∨
      (search np steps first idx best.1 best.2 = (closest np best (leavesOf steps first idx)).1 ∧ leavesOf steps first idx ≠ [])
  | [], _, _, _, _, h => by simp [nested] at h
  | s :: rest, first, idx, best, hg, h => by
    unfold nested at h
    unfold leavesOf search
    split at h
    · rename_i hc; rw [ite_eq_left hc, ite_eq_left hc]; exact Or.inl ⟨rfl, rfl⟩
    · rename_i hc
      rw [ite_eq_right hc, ite_eq_right hc]
      split at h
      · rename_i hc; rw [ite_eq_left hc, ite_eq_left hc]; exact search_spec np rest false idx best hg h
      · rename_i hc
        rw [ite_eq_right hc, ite_eq_right hc]
        right
        rw [List.all_eq_true] at h
        have fold : ∀ (cs : List Nat) (best : Nat × Int), Good np best → (∀ c ∈ cs, nested rest true c && nested.fits rest true c) →
            cs.foldl (init := best) (fun (leaf, ds) inner =>
              let dsInner := npDist np inner
              if dsInner < ds then
                let leaf2 := search np rest true inner leaf ds
                let dsLeaf2 := if inner = leaf2 then dsInner else npDist np leaf2
                if dsLeaf2 < ds then (leaf2, dsLeaf2) else (leaf, ds)
              else (leaf, ds)) = closest np best (cs.flatMap (leavesOf rest true)) := by
          intro cs
          induction cs with
          | nil => intro best _ _; rfl
          | cons c cs ih =>
            intro best hg hcs
            have hc := hcs c List.mem_cons_self
            rw [Bool.and_eq_true] at hc
            rw [List.foldl_cons, List.flatMap_cons, closest_append, ← ih _ (closest_good _ hg) fun d hd => hcs d (List.mem_cons_of_mem _ hd)]
            refine congrArg (fun b => List.foldl _ b cs) ?_
            obtain ⟨leaf, ds⟩ := best
            exact search_child hg hc.1 hc.2 (search_spec np rest true c _ hg hc.1)
        refine ⟨congrArg Prod.fst (fold _ best hg h), ?_⟩
        intro h0
        obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ (children_ne (node idx >>> 48) s)
        have h1 := List.flatMap_eq_nil_iff.1 h0 c hc
        have h2 := h c hc
        rw [Bool.and_eq_true] at h2
        rcases search_spec np rest true c best hg h2.1 with h3 | h3
        · rw [h1] at h3; cases h3.1
        · exact h3.2 h1

end MeasureProof
