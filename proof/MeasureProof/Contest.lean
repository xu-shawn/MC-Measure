import MeasureProof.Biome
import MeasureProof.Floats

/-! # Which biome is closest, for ranges of climates

`contest` in tile.c compares the distances to two biomes for all climates in some ranges at once, in single precision.
`duel_spec` says that it is right. Biome 0 is the surface here and `k + 1` is cave `k`, like in `RULES.pair`. -/

namespace MeasureProof

/-! ## Exactly

First without any rounding: how much further away one biome is than another one is a sum over the climate values, and each
part is somewhere between what it is at the ends of the range, or 0, or the peak for the depth. -/

/-- how much further the range `l1..h1` is than `l0..h0`, in squares -/
def gap (l0 h0 l1 h1 v : Int) : Int := out v l1 h1 * out v l1 h1 - out v l0 h0 * out v l0 h0

theorem mono_of_step {g : Int → Int} {b : Int} : ∀ (n : Nat) (a : Int), a + n = b → (∀ v, a ≤ v → v < b → g v ≤ g (v + 1)) → g a ≤ g b
  | 0, a, h, _ => by rw [← h]; simp
  | n + 1, a, h, hs => Int.le_trans (hs a (by omega) (by omega)) (mono_of_step n (a + 1) (by omega) fun v h1 h2 => hs v (by omega) h2)

theorem up {g : Int → Int} {a b : Int} (hab : a ≤ b) (hs : ∀ v, a ≤ v → v < b → g v ≤ g (v + 1)) : g a ≤ g b :=
  mono_of_step (b - a).toNat a (by omega) hs

theorem down {g : Int → Int} {a b : Int} (hab : a ≤ b) (hs : ∀ v, a ≤ v → v < b → g (v + 1) ≤ g v) : g b ≤ g a := by
  have := up (g := fun v => - g v) hab fun v h1 h2 => by have := hs v h1 h2; omega
  simpa using this

/-- the square of the distance one further up -/
theorem out_step {l h : Int} (hlh : l ≤ h) (v : Int) :
    (h - 1 ≤ v ∧ l ≤ v ∧ out v l h = v - h + 1 ∧ out (v + 1) l h * out (v + 1) l h = out v l h * out v l h + 2 * (v - h + 1) + 1) ∨
    (h - 1 ≤ v ∧ v < l ∧ out v l h = 1 ∧ out (v + 1) l h * out (v + 1) l h = out v l h * out v l h) ∨
    (l ≤ v ∧ v < h - 1 ∧ out v l h = 0 ∧ out (v + 1) l h * out (v + 1) l h = out v l h * out v l h) ∨
    (v < l ∧ v < h - 1 ∧ out v l h = l - v ∧ out (v + 1) l h * out (v + 1) l h = out v l h * out v l h - 2 * (l - v) + 1) := by
  have sq : ∀ x : Int, (x + 1) * (x + 1) = x * x + 2 * x + 1 := by intro x; grind
  have sq' : ∀ x : Int, (x - 1) * (x - 1) = x * x - 2 * x + 1 := by intro x; grind
  by_cases h1 : h - 1 ≤ v
  · by_cases h2 : l ≤ v
    · left
      have e : out v l h = v - h + 1 := by unfold out; repeat' split
                                           all_goals omega
      have e' : out (v + 1) l h = (v - h + 1) + 1 := by unfold out; repeat' split
                                                        all_goals omega
      rw [e, e', sq]; omega
    · right; left
      have e : out v l h = 1 := by unfold out; repeat' split
                                   all_goals omega
      have e' : out (v + 1) l h = 1 := by unfold out; repeat' split
                                          all_goals omega
      rw [e, e']; omega
  · by_cases h2 : l ≤ v
    · right; right; left
      have e : out v l h = 0 := by unfold out; repeat' split
                                   all_goals omega
      have e' : out (v + 1) l h = 0 := by unfold out; repeat' split
                                          all_goals omega
      rw [e, e']; omega
    · right; right; right
      have e : out v l h = l - v := by unfold out; repeat' split
                                       all_goals omega
      have e' : out (v + 1) l h = (l - v) - 1 := by unfold out; repeat' split
                                                    all_goals omega
      rw [e, e', sq']; omega

/-- What the comment at `Pair` in tile.h says, for `v` from `a` to `b`. `from` is the larger one of `l0 l1`, `to` the
smaller one of `h0 h1` -/
theorem gap_range {l0 h0 l1 h1 : Int} (p0 : l0 < h0) (p1 : l1 < h1) {a b v : Int} (hav : a ≤ v) (hvb : v ≤ b) :
    (gap l0 h0 l1 h1 a ≤ gap l0 h0 l1 h1 v ∨ gap l0 h0 l1 h1 b ≤ gap l0 h0 l1 h1 v ∨
      (a < h0 ∧ a < h1 ∧ l0 ≤ b ∧ l1 ≤ b ∧ 0 ≤ gap l0 h0 l1 h1 v)) ∧
    (gap l0 h0 l1 h1 v ≤ gap l0 h0 l1 h1 a ∨ gap l0 h0 l1 h1 v ≤ gap l0 h0 l1 h1 b ∨
      (a < h0 ∧ a < h1 ∧ l0 ≤ b ∧ l1 ≤ b ∧ gap l0 h0 l1 h1 v ≤ 0)) := by
  have e0 := Int.le_of_lt p0
  have e1 := Int.le_of_lt p1
  -- above the end of either range it goes one way, and below the start of either range too
  have rd : h0 ≤ h1 → ∀ w, h0 - 1 ≤ w → l0 ≤ w → gap l0 h0 l1 h1 (w + 1) ≤ gap l0 h0 l1 h1 w := by
    intro h w hw hw'; unfold gap
    rcases out_step e0 w with h2 | h2 | h2 | h2 <;> rcases out_step e1 w with h3 | h3 | h3 | h3 <;> omega
  have ru : h1 ≤ h0 → ∀ w, h1 - 1 ≤ w → l1 ≤ w → gap l0 h0 l1 h1 w ≤ gap l0 h0 l1 h1 (w + 1) := by
    intro h w hw hw'; unfold gap
    rcases out_step e0 w with h2 | h2 | h2 | h2 <;> rcases out_step e1 w with h3 | h3 | h3 | h3 <;> omega
  have ld : l0 ≤ l1 → ∀ w, w < l1 → w < h1 - 1 → gap l0 h0 l1 h1 (w + 1) ≤ gap l0 h0 l1 h1 w := by
    intro h w hw hw'; unfold gap
    rcases out_step e0 w with h2 | h2 | h2 | h2 <;> rcases out_step e1 w with h3 | h3 | h3 | h3 <;> omega
  have lu : l1 ≤ l0 → ∀ w, w < l0 → w < h0 - 1 → gap l0 h0 l1 h1 w ≤ gap l0 h0 l1 h1 (w + 1) := by
    intro h w hw hw'; unfold gap
    rcases out_step e0 w with h2 | h2 | h2 | h2 <;> rcases out_step e1 w with h3 | h3 | h3 | h3 <;> omega
  by_cases s0 : h0 ≤ l1
  · -- no shared part, and it goes down everywhere
    have all : ∀ w, gap l0 h0 l1 h1 (w + 1) ≤ gap l0 h0 l1 h1 w := by
      intro w; unfold gap
      rcases out_step e0 w with h2 | h2 | h2 | h2 <;> rcases out_step e1 w with h3 | h3 | h3 | h3 <;> omega
    exact ⟨Or.inr (Or.inl (down hvb fun w _ _ => all w)), Or.inl (down hav fun w _ _ => all w)⟩
  by_cases s1 : h1 ≤ l0
  · have all : ∀ w, gap l0 h0 l1 h1 w ≤ gap l0 h0 l1 h1 (w + 1) := by
      intro w; unfold gap
      rcases out_step e0 w with h2 | h2 | h2 | h2 <;> rcases out_step e1 w with h3 | h3 | h3 | h3 <;> omega
    exact ⟨Or.inl (up hav fun w _ _ => all w), Or.inr (Or.inl (up hvb fun w _ _ => all w))⟩
  have zero : ∀ w, l0 ≤ w → l1 ≤ w → w < h0 → w < h1 → gap l0 h0 l1 h1 w = 0 := by
    intro w h2 h3 h4 h5
    have e : out w l0 h0 = 0 := by unfold out; repeat' split
                                   all_goals omega
    have e' : out w l1 h1 = 0 := by unfold out; repeat' split
                                    all_goals omega
    unfold gap; rw [e, e']; rfl
  by_cases v0 : v < l0 ∨ v < l1
  · by_cases ho : l0 ≤ l1
    · have h2 := down hav fun w _ _ => ld ho w (by omega) (by omega)
      by_cases hb : b ≤ l1
      · have h3 := down hvb fun w _ _ => ld ho w (by omega) (by omega)
        exact ⟨Or.inr (Or.inl h3), Or.inl h2⟩
      · have h3 := down (show v ≤ l1 by omega) fun w _ _ => ld ho w (by omega) (by omega)
        rw [zero l1 (by omega) (by omega) (by omega) (by omega)] at h3
        exact ⟨Or.inr (Or.inr ⟨by omega, by omega, by omega, by omega, h3⟩), Or.inl h2⟩
    · have h2 := up hav fun w _ _ => lu (by omega) w (by omega) (by omega)
      by_cases hb : b ≤ l0
      · have h3 := up hvb fun w _ _ => lu (by omega) w (by omega) (by omega)
        exact ⟨Or.inl h2, Or.inr (Or.inl h3)⟩
      · have h3 := up (show v ≤ l0 by omega) fun w _ _ => lu (by omega) w (by omega) (by omega)
        rw [zero l0 (by omega) (by omega) (by omega) (by omega)] at h3
        exact ⟨Or.inl h2, Or.inr (Or.inr ⟨by omega, by omega, by omega, by omega, h3⟩)⟩
  · by_cases v1 : v < h0 ∧ v < h1
    · have h2 := zero v (by omega) (by omega) v1.1 v1.2
      exact ⟨Or.inr (Or.inr ⟨by omega, by omega, by omega, by omega, by omega⟩), Or.inr (Or.inr ⟨by omega, by omega, by omega, by omega, by omega⟩)⟩
    · by_cases ho : h0 ≤ h1
      · have h2 := down hvb fun w _ _ => rd ho w (by omega) (by omega)
        by_cases ha : h0 - 1 ≤ a
        · have h3 := down hav fun w _ _ => rd ho w (by omega) (by omega)
          exact ⟨Or.inr (Or.inl h2), Or.inl h3⟩
        · have h3 := down (show h0 - 1 ≤ v by omega) fun w _ _ => rd ho w (by omega) (by omega)
          rw [zero (h0 - 1) (by omega) (by omega) (by omega) (by omega)] at h3
          exact ⟨Or.inr (Or.inl h2), Or.inr (Or.inr ⟨by omega, by omega, by omega, by omega, h3⟩)⟩
      · have h2 := up hvb fun w _ _ => ru (by omega) w (by omega) (by omega)
        by_cases ha : h1 - 1 ≤ a
        · have h3 := up hav fun w _ _ => ru (by omega) w (by omega) (by omega)
          exact ⟨Or.inl h3, Or.inr (Or.inl h2)⟩
        · have h3 := up (show h1 - 1 ≤ v by omega) fun w _ _ => ru (by omega) w (by omega) (by omega)
          rw [zero (h1 - 1) (by omega) (by omega) (by omega) (by omega)] at h3
          exact ⟨Or.inr (Or.inr ⟨by omega, by omega, by omega, by omega, h3⟩), Or.inr (Or.inl h2)⟩

/-- the ranges of biome `i`: the surface for 0, or cave `i - 1` -/
def lowOf (i a : Nat) : Int := match i with | 0 => (ends a).1 | k + 1 => ((caves[k]?).map (·.lo a)).getD 0
def highOf (i a : Nat) : Int := match i with | 0 => (ends a).2 | k + 1 => ((caves[k]?).map (·.hi a)).getD 0

/-- how many biomes there are to compare, `RULES.ncave + 1` -/
def biomes : Nat := caves.length + 1

theorem proper_ranges : ∀ i < biomes, ∀ a < 5, lowOf i a < highOf i a ∧ -12000 ≤ lowOf i a ∧ lowOf i a ≤ 12000 ∧ -12000 ≤ highOf i a ∧ highOf i a ≤ 12000 := by
  decide +kernel

theorem cave_depths : ∀ i < biomes, i = 0 ∨ (lowOf i D = 2000 ∧ highOf i D = 9000) ∨ (lowOf i D = 11000 ∧ highOf i D = 11000) := by
  decide +kernel

/-- the distance to a biome in depth. The surface is at 0 and at 10000 -/
def outDepth (i : Nat) (d : Int) : Int := if i = 0 then min (out d 0 0) (out d 10000 10000) else out d (lowOf i D) (highOf i D)

/-- `RULES.pair[i][j].peak` -/
def peak (i j : Nat) : Int :=
  if i = 0 ∧ j ≠ 0 ∧ lowOf j D < highOf j D then -25000000 else if j = 0 ∧ i ≠ 0 ∧ lowOf i D < highOf i D then 25000000 else 0

/-- how much further away biome `j` is than biome `i` in depth, in squares -/
def gapDepth (i j : Nat) (d : Int) : Int := outDepth j d * outDepth j d - outDepth i d * outDepth i d

/-- the square of the distance to the surface one further up -/
theorem surface_step (v : Int) :
    (v < 0 ∧ outDepth 0 v = - v ∧ outDepth 0 (v + 1) * outDepth 0 (v + 1) = if v = -1 then 1 else outDepth 0 v * outDepth 0 v + 2 * v + 1) ∨
    (0 ≤ v ∧ v < 5000 ∧ outDepth 0 v = v + 1 ∧ outDepth 0 (v + 1) * outDepth 0 (v + 1) = if v = 4999 then 25000000 else outDepth 0 v * outDepth 0 v + 2 * (v + 1) + 1) ∨
    (5000 ≤ v ∧ v < 10000 ∧ outDepth 0 v = 10000 - v ∧ outDepth 0 (v + 1) * outDepth 0 (v + 1) = if v = 9999 then 1 else outDepth 0 v * outDepth 0 v - 2 * (10000 - v) + 1) ∨
    (10000 ≤ v ∧ outDepth 0 v = v - 9999 ∧ outDepth 0 (v + 1) * outDepth 0 (v + 1) = outDepth 0 v * outDepth 0 v + 2 * (v - 9999) + 1) := by
  have f : ∀ w : Int, outDepth 0 w = if w < 0 then - w else if w < 5000 then w + 1 else if w < 10000 then 10000 - w else w - 9999 := by
    intro w; unfold outDepth out; repeat' split
    all_goals omega
  have sq : ∀ x : Int, (x + 1) * (x + 1) = x * x + 2 * x + 1 := by intro x; grind
  have sq' : ∀ x : Int, (x - 1) * (x - 1) = x * x - 2 * x + 1 := by intro x; grind
  by_cases h0 : v < 0
  · left
    have e : outDepth 0 v = - v := by rw [f]; repeat' split
                                      all_goals omega
    refine ⟨h0, e, ?_⟩
    split
    · rename_i h; subst h; decide
    · have e' : outDepth 0 (v + 1) = - v - 1 := by rw [f]; repeat' split
                                                   all_goals omega
      rw [e, e', sq']; omega
  by_cases h1 : v < 5000
  · right; left
    have e : outDepth 0 v = v + 1 := by rw [f]; repeat' split
                                        all_goals omega
    refine ⟨by omega, h1, e, ?_⟩
    split
    · rename_i h; subst h; decide
    · have e' : outDepth 0 (v + 1) = v + 1 + 1 := by rw [f]; repeat' split
                                                     all_goals omega
      rw [e, e', sq]
  by_cases h2 : v < 10000
  · right; right; left
    have e : outDepth 0 v = 10000 - v := by rw [f]; repeat' split
                                            all_goals omega
    refine ⟨by omega, h2, e, ?_⟩
    split
    · rename_i h; subst h; decide
    · have e' : outDepth 0 (v + 1) = 10000 - v - 1 := by rw [f]; repeat' split
                                                         all_goals omega
      rw [e, e', sq']
  · right; right; right
    have e : outDepth 0 v = v - 9999 := by rw [f]; repeat' split
                                           all_goals omega
    have e' : outDepth 0 (v + 1) = v - 9999 + 1 := by rw [f]; repeat' split
                                                      all_goals omega
    exact ⟨by omega, e, by rw [e, e', sq]⟩

theorem depth_surface {i : Nat} (hi : lowOf i D = 2000 ∧ highOf i D = 9000) (h0 : i ≠ 0) :
    (∀ v, v < 4999 → gapDepth 0 i (v + 1) ≤ gapDepth 0 i v) ∧ (∀ v, 5000 ≤ v → gapDepth 0 i v ≤ gapDepth 0 i (v + 1)) ∧
      gapDepth 0 i 4999 = -25000000 ∧ gapDepth 0 i 5000 = -25000000 := by
  have e : ∀ v, outDepth i v = out v 2000 9000 := by intro v; unfold outDepth; rw [ite_eq_right h0, hi.1, hi.2]
  refine ⟨fun v hv => ?_, fun v hv => ?_, ?_, ?_⟩
  · unfold gapDepth; rw [e, e]
    rcases surface_step v with h | h | h | h <;> rcases out_step (l := 2000) (h := 9000) (by omega) v with h' | h' | h' | h' <;>
      (try split at h) <;> try omega
    all_goals (rename_i h2; subst h2; simp only [h.2.1, h'.2.2.1] at *; omega)
  · unfold gapDepth; rw [e, e]
    rcases surface_step v with h | h | h | h <;> rcases out_step (l := 2000) (h := 9000) (by omega) v with h' | h' | h' | h' <;>
      (try split at h) <;> try omega
    all_goals (rename_i h2; subst h2; simp only [h.2.2.1, h'.2.2.1] at *; omega)
  · unfold gapDepth; rw [e]; decide
  · unfold gapDepth; rw [e]; decide

theorem gapDepth_swap (i j : Nat) (v : Int) : gapDepth j i v = - gapDepth i j v := by unfold gapDepth; omega

theorem peak_swap {i j : Nat} (_h : i ≠ j) : peak j i = - peak i j := by
  unfold peak
  repeat' split
  all_goals omega

/-- a number at `v` is between those at `a` and `b`, or it goes to a peak at 4999 and 5000 between them -/
def Within (g : Int → Int) (p a b v : Int) : Prop :=
  (g a ≤ g v ∨ g b ≤ g v ∨ (p < 0 ∧ a < 5000 ∧ 4999 ≤ b ∧ p ≤ g v)) ∧
  (g v ≤ g a ∨ g v ≤ g b ∨ (0 < p ∧ a < 5000 ∧ 4999 ≤ b ∧ g v ≤ p))

theorem within_down {g : Int → Int} {p a b v : Int} (hav : a ≤ v) (hvb : v ≤ b) (h : ∀ w, g (w + 1) ≤ g w) : Within g p a b v :=
  ⟨Or.inr (Or.inl (down hvb fun w _ _ => h w)), Or.inl (down hav fun w _ _ => h w)⟩

theorem within_up {g : Int → Int} {p a b v : Int} (hav : a ≤ v) (hvb : v ≤ b) (h : ∀ w, g w ≤ g (w + 1)) : Within g p a b v :=
  ⟨Or.inl (up hav fun w _ _ => h w), Or.inr (Or.inl (up hvb fun w _ _ => h w))⟩

/-- one half of `depth_range` -/
theorem depth_half {i j : Nat} (hi : i < biomes) (hj : j < biomes) (hij : i = 0 ∨ (i ≠ 0 ∧ j ≠ 0)) {a b v : Int} (hav : a ≤ v) (hvb : v ≤ b) (hne : i ≠ j) :
    Within (gapDepth i j) (peak i j) a b v := by
  rcases hij with rfl | ⟨h0, h0'⟩
  · rcases cave_depths j hj with h | h | h
    · omega
    · have hp : peak 0 j = -25000000 := by unfold peak; rw [ite_eq_left ⟨rfl, by omega, by omega⟩]
      obtain ⟨hd, hu, e1, e2⟩ := depth_surface h (by omega)
      rw [hp]
      by_cases hv : v < 5000
      · have h1 := down hav fun w _ _ => hd w (by omega)
        by_cases hb : b < 4999
        · exact ⟨Or.inr (Or.inl (down hvb fun w _ _ => hd w (by omega))), Or.inl h1⟩
        · have h2 := down (show v ≤ 4999 by omega) fun w _ _ => hd w (by omega)
          exact ⟨Or.inr (Or.inr ⟨by omega, by omega, by omega, by omega⟩), Or.inl h1⟩
      · have h1 := up hvb fun w _ _ => hu w (by omega)
        by_cases ha : 5000 ≤ a
        · exact ⟨Or.inl (up hav fun w _ _ => hu w (by omega)), Or.inr (Or.inl h1)⟩
        · have h2 := up (show 5000 ≤ v by omega) fun w _ _ => hu w (by omega)
          exact ⟨Or.inr (Or.inr ⟨by omega, by omega, by omega, by omega⟩), Or.inr (Or.inl h1)⟩
    · refine within_down hav hvb fun w => ?_
      have e : ∀ v, outDepth j v = out v 11000 11000 := by intro v; unfold outDepth; rw [ite_eq_right (by omega), h.1, h.2]
      unfold gapDepth; rw [e, e]
      rcases surface_step w with h | h | h | h <;> rcases out_step (l := 11000) (h := 11000) (by omega) w with h' | h' | h' | h' <;>
        (try split at h) <;> try omega
      all_goals (rename_i h2; subst h2; first | (simp only [h.2.1, h'.2.2.1] at *; omega) | (simp only [h.2.2.1, h'.2.2.1] at *; omega))
  · have e : ∀ v, outDepth i v = out v (lowOf i D) (highOf i D) := by intro v; unfold outDepth; rw [ite_eq_right h0]
    have e' : ∀ v, outDepth j v = out v (lowOf j D) (highOf j D) := by intro v; unfold outDepth; rw [ite_eq_right h0']
    rcases cave_depths i hi with h | h | h
    · omega
    · rcases cave_depths j hj with h' | h' | h'
      · omega
      · refine within_down hav hvb fun w => ?_
        unfold gapDepth; rw [e, e', e, e', h.1, h.2, h'.1, h'.2]; omega
      · refine within_down hav hvb fun w => ?_
        unfold gapDepth; rw [e, e', e, e', h.1, h.2, h'.1, h'.2]
        rcases out_step (l := 2000) (h := 9000) (by omega) w with h | h | h | h <;> rcases out_step (l := 11000) (h := 11000) (by omega) w with h' | h' | h' | h' <;> omega
    · rcases cave_depths j hj with h' | h' | h'
      · omega
      · refine within_up hav hvb fun w => ?_
        unfold gapDepth; rw [e, e', e, e', h.1, h.2, h'.1, h'.2]
        rcases out_step (l := 2000) (h := 9000) (by omega) w with h | h | h | h <;> rcases out_step (l := 11000) (h := 11000) (by omega) w with h' | h' | h' | h' <;> omega
      · refine within_down hav hvb fun w => ?_
        unfold gapDepth; rw [e, e', e, e', h.1, h.2, h'.1, h'.2]; omega

/-- the same for the depth: it only turns around at the peak -/
theorem depth_range {i j : Nat} (hi : i < biomes) (hj : j < biomes) (hne : i ≠ j) {a b v : Int} (hav : a ≤ v) (hvb : v ≤ b) :
    Within (gapDepth i j) (peak i j) a b v := by
  by_cases h : i = 0 ∨ (i ≠ 0 ∧ j ≠ 0)
  · exact depth_half hi hj h hav hvb hne
  · have := depth_half hj hi (Or.inl (by omega)) hav hvb (Ne.symm hne)
    unfold Within at this ⊢
    rw [peak_swap hne, gapDepth_swap i j, gapDepth_swap i j, gapDepth_swap i j] at this
    omega

/-! ## With rounding -/

/-- `Side` in tile.h -/
structure Side where
  axis : Nat
  l0 : Int
  h0 : Int
  l1 : Int
  h1 : Int

/-- `RULES.pair[i][j].side`: the climate values where the two biomes have other ranges -/
def sides (i j : Nat) : List Side :=
  ((List.range 5).filter fun a => lowOf i a != lowOf j a || highOf i a != highOf j a).map fun a =>
    ⟨a, lowOf i a, highOf i a, lowOf j a, highOf j a⟩

/-- the range of a climate value -/
structure Span where
  lo : Rat
  hi : Rat

def Span.has (s : Span) (v : Rat) : Prop := s.lo ≤ v ∧ v ≤ s.hi

/-- `outside` -/
def outside (F : Floats) (x : Rat) (lo hi : Int) : Rat := vmax (vmax (F.sub x (F.sub hi 1)) (F.sub lo x)) 0

/-- `outside_depth` -/
def outsideDepth (F : Floats) (x : Rat) (i : Nat) : Rat :=
  if i = 0 then vmin (outside F x 0 0) (outside F x 10000 10000) else outside F x (lowOf i D) (highOf i D)

/-- `lo`, `hi` and `sum` in `contest` -/
structure Sums where
  lo : Rat
  hi : Rat
  sum : Rat

/-- `(p1 - p0) * (p1 + p0)` -/
def squares (F : Floats) (p1 p0 : Rat) : Rat := F.mul (F.sub p1 p0) (F.add p1 p0)

/-- what `contest` starts with for one opponent: the depth -/
def duelDepth (F : Floats) (y : Span) (i j : Nat) : Sums :=
  let p := squares F (outsideDepth F y.lo j) (outsideDepth F y.lo i)
  let q := squares F (outsideDepth F y.hi j) (outsideDepth F y.hi i)
  let lo := vmin p q
  let hi := vmax p q
  let inn := y.lo < 5000 ∧ y.hi ≥ 4999
  let hi := if peak i j > 0 ∧ inn then (peak i j : Rat) else hi
  let lo := if peak i j < 0 ∧ inn then (peak i j : Rat) else lo
  ⟨lo, hi, vmax (-lo) hi⟩

/-- the body of the loop over the sides -/
def duelSide (F : Floats) (y : Nat → Span) (x : Sums) (s : Side) : Sums :=
  let v := y s.axis
  let p := squares F (outside F v.lo s.l1 s.h1) (outside F v.lo s.l0 s.h0)
  let q := squares F (outside F v.hi s.l1 s.h1) (outside F v.hi s.l0 s.h0)
  let inn := v.lo < (min s.h0 s.h1 : Int) ∧ v.hi ≥ (max s.l0 s.l1 : Int)
  let l := if inn then vmin (vmin p q) 0 else vmin p q
  let h := if inn then vmax (vmax p q) 0 else vmax p q
  ⟨F.add x.lo l, F.add x.hi h, F.add x.sum (vmax (-l) h)⟩

/-- how much further biome `j` is than biome `i` -/
def duel (F : Floats) (y : Nat → Span) (i j : Nat) : Sums := (sides i j).foldl (duelSide F y) (duelDepth F (y D) i j)

/-- `1e-6f` -/
def millionth : Rat := 8796093 / 8796093022208

/-- `y[a]`: whole numbers up to FURTHEST -/
def cut (x : Span) : Span := ⟨trunc (vmax x.lo (-1000000)), trunc (vmin x.hi 1000000)⟩

/-- what `contest` returns for one lane: whether the biome wins, `lose`, and `more` -/
structure Outcome where
  win : Bool
  lose : Bool
  more : Nat → Bool

/-- `contest` for biome `i` (`who + 1`) and the biomes in `against` -/
def contest (F : Floats) (x : Nat → Span) (i : Nat) (against : Nat → Bool) : Outcome :=
  let y := fun a => cut (x a)
  let more := fun j => against j && j != i && !decide ((duel F y i j).lo > F.mul (duel F y i j).sum millionth)
  { win := (List.range biomes).all fun j => !more j
    lose := (List.range biomes).any fun j => against j && j != i && decide ((duel F y i j).hi < -F.mul (duel F y i j).sum millionth)
    more := more }

/-! ### The numbers are close to the exact ones -/

theorem outside_eq (F : Floats) {x lo hi : Int} (hx : -1000000 ≤ x ∧ x ≤ 1000000) (h1 : -12000 ≤ lo ∧ lo ≤ 12000) (h2 : -12000 ≤ hi ∧ hi ≤ 12000)
    (h : lo ≤ hi) : outside F x lo hi = (out x lo hi : Int) := by
  unfold outside Floats.sub
  rw [show (hi : Rat) - 1 = ((hi - 1 : Int) : Rat) by push_cast; rfl, F.whole _ (by omega) (by omega),
    show (x : Rat) - ((hi - 1 : Int) : Rat) = ((x - (hi - 1) : Int) : Rat) by push_cast; rfl, F.whole _ (by omega) (by omega),
    show (lo : Rat) - (x : Rat) = ((lo - x : Int) : Rat) by push_cast; rfl, F.whole _ (by omega) (by omega)]
  unfold vmax out
  simp only [gt_iff_lt, Rat.intCast_lt_intCast]
  have z : (0 : Rat) = ((0 : Int) : Rat) := rfl
  rw [z]
  repeat' split
  all_goals simp only [Rat.intCast_lt_intCast] at *
  all_goals congr 1
  all_goals omega

theorem outsideDepth_eq (F : Floats) {x : Int} {i : Nat} (hi : i < biomes) (hx : -1000000 ≤ x ∧ x ≤ 1000000) :
    outsideDepth F x i = (outDepth i x : Int) := by
  unfold outsideDepth outDepth
  by_cases h0 : i = 0
  · rw [ite_eq_left h0, ite_eq_left h0, outside_eq F hx (by omega) (by omega) (by omega), outside_eq F hx (by omega) (by omega) (by omega)]
    unfold vmin
    rw [Int.min_def]
    simp only [Rat.intCast_lt_intCast]
    repeat' split
    all_goals congr 1
    all_goals omega
  · rw [ite_eq_right h0, ite_eq_right h0]
    rcases cave_depths i hi with h | h | h
    · omega
    · rw [h.1, h.2]; exact outside_eq F hx (by omega) (by omega) (by omega)
    · rw [h.1, h.2]; exact outside_eq F hx (by omega) (by omega) (by omega)

theorem out_bound {x lo hi : Int} (hx : -1000000 ≤ x ∧ x ≤ 1000000) (h1 : -12000 ≤ lo ∧ lo ≤ 12000) (h2 : -12000 ≤ hi ∧ hi ≤ 12000) :
    0 ≤ out x lo hi ∧ out x lo hi ≤ 1012001 := by
  unfold out; repeat' split
  all_goals omega

/-- the difference of the squares is rounded once -/
theorem squares_eq (F : Floats) {p1 p0 : Int} (h1 : 0 ≤ p1 ∧ p1 ≤ 1012001) (h0 : 0 ≤ p0 ∧ p0 ≤ 1012001) :
    squares F p1 p0 = F.round ((p1 * p1 - p0 * p0 : Int) : Rat) := by
  unfold squares Floats.mul Floats.sub Floats.add
  rw [show (p1 : Rat) - p0 = ((p1 - p0 : Int) : Rat) by push_cast; rfl, F.whole _ (by omega) (by omega),
    show (p1 : Rat) + p0 = ((p1 + p0 : Int) : Rat) by push_cast; rfl, F.whole _ (by omega) (by omega)]
  congr 1
  push_cast
  grind

/-- it never gets further than the peak -/
theorem peak_most {i j : Nat} (hi : i < biomes) (hj : j < biomes) (hne : i ≠ j) (v : Int) :
    (0 < peak i j → gapDepth i j v ≤ peak i j) ∧ (peak i j < 0 → peak i j ≤ gapDepth i j v) := by
  have half : ∀ j < biomes, j ≠ 0 → peak 0 j < 0 → peak 0 j ≤ gapDepth 0 j v := by
    intro j hj h0 hp
    rcases cave_depths j hj with h | h | h
    · omega
    · obtain ⟨hd, hu, e1, e2⟩ := depth_surface h h0
      have : peak 0 j = -25000000 := by unfold peak; rw [ite_eq_left ⟨rfl, h0, by omega⟩]
      by_cases hv : v < 5000
      · have := down (show v ≤ 4999 by omega) fun w _ _ => hd w (by omega); omega
      · have := up (show 5000 ≤ v by omega) fun w _ _ => hu w (by omega); omega
    · unfold peak at hp; rw [ite_eq_right (by omega), ite_eq_right (by omega)] at hp; omega
  by_cases h0 : i = 0
  · subst h0
    refine ⟨fun h => ?_, half j hj (by omega)⟩
    unfold peak at h; repeat' split at h
    all_goals omega
  · by_cases h1 : j = 0
    · subst h1
      rw [peak_swap (Ne.symm h0), gapDepth_swap 0 i]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have := half i hi h0 (by omega); omega
      · unfold peak at h; repeat' split at h
        all_goals omega
    · have : peak i j = 0 := by unfold peak; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      omega

/-- a bit over 2^-24 -/
abbrev tiny : Rat := 1 / 16000000

/-- the calculated range of one difference is right up to a small part of the numbers in it -/
def Near (l h g : Rat) : Prop := l ≤ g + tiny * vmax (-l) h ∧ g ≤ h + tiny * vmax (-l) h

theorem side_near (F : Floats) {P Q g : Rat} {inn : Prop} [Decidable inn] (cP : On 50 P) (cQ : On 50 Q)
    (h1 : P ≤ g ∨ Q ≤ g ∨ (inn ∧ 0 ≤ g)) (h2 : g ≤ P ∨ g ≤ Q ∨ (inn ∧ g ≤ 0)) :
    Near (if inn then vmin (vmin (F.round P) (F.round Q)) 0 else vmin (F.round P) (F.round Q))
      (if inn then vmax (vmax (F.round P) (F.round Q)) 0 else vmax (F.round P) (F.round Q)) g := by
  have p1 := F.pos P (cP.more 50); have p2 := F.neg P (cP.more 50); have q1 := F.pos Q (cQ.more 50); have q2 := F.neg Q (cQ.more 50)
  generalize F.round P = p at *
  generalize F.round Q = q at *
  unfold Near vmax vmin tiny
  constructor <;> repeat' split
  all_goals grind

theorem depth_near (F : Floats) {P Q g k : Rat} {inn up dn : Prop} [Decidable inn] [Decidable up] [Decidable dn] (cP : On 50 P) (cQ : On 50 Q)
    (hu : up ↔ 0 < k) (hd : dn ↔ k < 0) (h1 : P ≤ g ∨ Q ≤ g ∨ (k < 0 ∧ inn ∧ k ≤ g)) (h2 : g ≤ P ∨ g ≤ Q ∨ (0 < k ∧ inn ∧ g ≤ k))
    (h3 : 0 < k → P ≤ k ∧ Q ≤ k ∧ g ≤ k) (h4 : k < 0 → k ≤ P ∧ k ≤ Q ∧ k ≤ g) :
    Near (if dn ∧ inn then k else vmin (F.round P) (F.round Q)) (if up ∧ inn then k else vmax (F.round P) (F.round Q)) g := by
  have p1 := F.pos P (cP.more 50); have p2 := F.neg P (cP.more 50); have q1 := F.pos Q (cQ.more 50); have q2 := F.neg Q (cQ.more 50)
  generalize F.round P = p at *
  generalize F.round Q = q at *
  unfold Near vmax vmin tiny
  constructor <;> repeat' split
  all_goals grind

theorem On.vmax {k : Nat} {x y : Rat} (hx : On k x) (hy : On k y) : On k (vmax x y) := by unfold MeasureProof.vmax; split <;> assumption
theorem On.ite {k : Nat} {c : Prop} [Decidable c] {x y : Rat} (hx : On k x) (hy : On k y) : On k (if c then x else y) := by split <;> assumption
theorem On.vmin {k : Nat} {x y : Rat} (hx : On k x) (hy : On k y) : On k (vmin x y) := by unfold MeasureProof.vmin; split <;> assumption

/-- the sums after some steps: `t` is the exact sum of what `sum` adds up, and `e` how much of it they can be off by -/
structure Sums.Near (x : Sums) (g t e : Rat) : Prop where
  lo : x.lo ≤ g + e * t
  hi : g ≤ x.hi + e * t
  lo' : - t - e * t ≤ x.lo
  hi' : x.hi ≤ t + e * t
  sum : t - e * t ≤ x.sum
  pos : 0 ≤ t
  on : On 50 x.lo ∧ On 50 x.hi ∧ On 50 x.sum

theorem Sums.near_add (F : Floats) {x : Sums} {g t e : Rat} (h : x.Near g t e) (e1 : tiny ≤ e) (e2 : e ≤ 1 / 1000) {l r d : Rat}
    (hd : MeasureProof.Near l r d) (cl : On 50 l) (cr : On 50 r) (h0 : x.sum ≤ t + e * t) :
    (Sums.mk (F.add x.lo l) (F.add x.hi r) (F.add x.sum (vmax (-l) r))).Near (g + d) (t + vmax (-l) r) (e + tiny) ∧
      F.add x.sum (vmax (-l) r) ≤ (t + vmax (-l) r) + (e + tiny) * (t + vmax (-l) r) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, c1, c2, c3⟩ := h
  have cm := cl.neg.vmax cr
  obtain ⟨b1, b2⟩ := hd
  have m1 : -l ≤ vmax (-l) r := by unfold vmax; split <;> grind
  have m2 : r ≤ vmax (-l) r := by unfold vmax; split <;> grind
  generalize vmax (-l) r = m at *
  have m0 : 0 ≤ m := by unfold tiny at *; grind
  have x1 : (e + tiny) * (t + m) = e * t + tiny * t + e * m + tiny * m := by grind
  have x2 : tiny * m ≤ e * m := Rat.mul_le_mul_of_nonneg_right e1 m0
  have x3 : e * t ≤ 1 / 1000 * t := Rat.mul_le_mul_of_nonneg_right e2 a6
  have x4 : 0 ≤ e * t := Rat.mul_nonneg (by unfold tiny at e1; grind) a6
  have k1 := F.keeps _ (c1.add cl); have k2 := F.keeps _ (c2.add cr); have k3 := F.keeps _ (c3.add cm)
  have r1 := F.pos (x.lo + l) ((c1.add cl).more 50); have r2 := F.neg (x.lo + l) ((c1.add cl).more 50)
  have r3 := F.pos (x.hi + r) ((c2.add cr).more 50); have r4 := F.neg (x.hi + r) ((c2.add cr).more 50)
  have r5 := F.pos (x.sum + m) ((c3.add cm).more 50)
  unfold Floats.add
  generalize F.round (x.lo + l) = lo at *
  generalize F.round (x.hi + r) = hi at *
  generalize F.round (x.sum + m) = sum at *
  generalize e * t = et at *
  generalize e * m = em at *
  unfold tiny at *
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, k1, k2, k3⟩, ?_⟩
  all_goals (try dsimp only)
  all_goals (try rw [x1])
  all_goals grind

/-- how far away biome `i` is, in squares -/
def distOf (np : NP) (i : Nat) : Int :=
  match i with
  | 0 => surfaceDist np
  | k + 1 => ((caves[k]?).map (·.dist np)).getD 0

theorem distOf_eq (np : NP) {i : Nat} (hi : i < biomes) : distOf np i =
    ((List.range 5).map fun a => out (np (place a)) (lowOf i a) (highOf i a) * out (np (place a)) (lowOf i a) (highOf i a)).sum +
      outDepth i (np (place D)) * outDepth i (np (place D)) := by
  have hr : List.range 5 = [T, H, C, E, W] := by decide
  have hp := proper_ranges i hi
  rw [hr]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  cases i with
  | zero =>
    show surfaceDist np = _
    unfold surfaceDist
    have hd : ∀ d : Int, far d (if d < 5000 then 0 else 10000) (if d < 5000 then 0 else 10000) = outDepth 0 d * outDepth 0 d := by
      intro d
      rw [far_eq (Int.le_refl _)]
      have : out d (if d < 5000 then 0 else 10000) (if d < 5000 then 0 else 10000) = outDepth 0 d := by
        unfold outDepth out; repeat' split
        all_goals omega
      rw [this]
    dsimp only
    have hp : ∀ a < 5, (ends a).1 ≤ (ends a).2 := fun a ha => Int.le_of_lt (hp a ha).1
    rw [hd, far_eq (hp T (by decide)), far_eq (hp H (by decide)), far_eq (hp C (by decide)), far_eq (hp E (by decide)), far_eq (hp W (by decide))]
    simp only [lowOf, highOf]
    omega
  | succ k =>
    have hk : k < caves.length := by unfold biomes at hi; omega
    have e : caves[k]? = some caves[k] := List.getElem?_eq_getElem hk
    have hc : caves[k] ∈ caves := List.getElem_mem hk
    generalize caves[k] = c at e hc
    have hle := caves_proper c hc
    have hl : ∀ a, lowOf (k + 1) a = c.lo a ∧ highOf (k + 1) a = c.hi a := by intro a; unfold lowOf highOf; dsimp only; rw [e]; exact ⟨rfl, rfl⟩
    show ((caves[k]?).map (·.dist np)).getD 0 = _
    unfold outDepth
    rw [e, ite_eq_right (by omega)]
    simp only [(hl _).1, (hl _).2, Option.map_some, Option.getD_some]
    unfold Cave.dist
    rw [far_eq (hle T (by decide)), far_eq (hle H (by decide)), far_eq (hle C (by decide)), far_eq (hle E (by decide)),
      far_eq (hle W (by decide)), far_eq (hle D (by decide))]
    omega

theorem sum_filter {p : Nat → Bool} {f : Nat → Int} (h : ∀ a, p a = false → f a = 0) : ∀ l : List Nat, ((l.filter p).map f).sum = (l.map f).sum
  | [] => rfl
  | a :: l => by
    rw [List.filter_cons, List.map_cons, List.sum_cons]
    split
    · rw [List.map_cons, List.sum_cons, sum_filter h l]
    · rename_i hp; rw [sum_filter h l, h a (Bool.eq_false_iff.2 hp)]; omega

theorem sum_map_sub (f g : Nat → Int) : ∀ l : List Nat, (l.map fun a => f a - g a).sum = (l.map f).sum - (l.map g).sum
  | [] => rfl
  | a :: l => by simp only [List.map_cons, List.sum_cons, sum_map_sub f g l]; omega

/-- so the difference of two distances is the sum of the parts that `contest` adds up -/
theorem distOf_sub (np : NP) {i j : Nat} (hi : i < biomes) (hj : j < biomes) : distOf np j - distOf np i =
    gapDepth i j (np (place D)) + ((sides i j).map fun s => gap s.l0 s.h0 s.l1 s.h1 (np (place s.axis))).sum := by
  unfold sides
  rw [List.map_map, distOf_eq np hi, distOf_eq np hj]
  rw [show ((fun s : Side => gap s.l0 s.h0 s.l1 s.h1 (np (place s.axis))) ∘ fun a => (⟨a, lowOf i a, highOf i a, lowOf j a, highOf j a⟩ : Side)) =
    fun a => gap (lowOf i a) (highOf i a) (lowOf j a) (highOf j a) (np (place a)) from rfl]
  rw [sum_filter fun a ha => ?_]
  · unfold gap; rw [sum_map_sub]; unfold gapDepth; omega
  · simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at ha
    unfold gap; rw [ha.1, ha.2]; omega

/-- a range of floats has a whole number in it, when its ends are rounded towards 0 -/
def Span.hasInt (s : Span) (n : Int) : Prop := trunc s.lo ≤ n ∧ n ≤ trunc s.hi

theorem cut_spec {x : Span} {n : Int} (h : x.hasInt n) (hn : -1000000 ≤ n ∧ n ≤ 1000000) :
    ∃ m M : Int, cut x = ⟨m, M⟩ ∧ -1000000 ≤ m ∧ m ≤ n ∧ n ≤ M ∧ M ≤ 1000000 := by
  refine ⟨_, _, rfl, ?_, ?_, ?_, ?_⟩
  · have := trunc_mono (x := ((-1000000 : Int) : Rat)) (y := vmax x.lo (-1000000)) (by unfold vmax; split <;> grind)
    rw [trunc_int] at this; exact this
  · unfold vmax; split
    · exact h.1
    · have := trunc_int (-1000000); have e : ((-1000000 : Int) : Rat) = -1000000 := rfl
      rw [e] at this; omega
  · unfold vmin; split
    · exact h.2
    · have := trunc_int 1000000; have e : ((1000000 : Int) : Rat) = 1000000 := rfl
      rw [e] at this; omega
  · have := trunc_mono (x := vmin x.hi 1000000) (y := ((1000000 : Int) : Rat)) (by unfold vmin; split <;> grind)
    rw [trunc_int] at this; exact this

theorem duelSide_near (F : Floats) {y : Nat → Span} {i j a : Nat} (hi : i < biomes) (hj : j < biomes) (ha : a < 5) {n m M : Int}
    (hy : y a = ⟨m, M⟩) (h1 : -1000000 ≤ m) (h2 : m ≤ n) (h3 : n ≤ M) (h4 : M ≤ 1000000) :
    ∃ l h, (Near l h (gap (lowOf i a) (highOf i a) (lowOf j a) (highOf j a) n : Int) ∧ On 50 l ∧ On 50 h) ∧
      ∀ x, duelSide F y x ⟨a, lowOf i a, highOf i a, lowOf j a, highOf j a⟩ = ⟨F.add x.lo l, F.add x.hi h, F.add x.sum (vmax (-l) h)⟩ := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := proper_ranges i hi a ha
  obtain ⟨q1, q2, q3, q4, q5⟩ := proper_ranges j hj a ha
  refine ⟨_, _, ?_, fun x => rfl⟩
  dsimp only
  rw [hy]
  dsimp only
  rw [outside_eq F (x := m) (by omega) (by omega) (by omega) (by omega), outside_eq F (x := m) (by omega) (by omega) (by omega) (by omega),
    outside_eq F (x := M) (by omega) (by omega) (by omega) (by omega), outside_eq F (x := M) (by omega) (by omega) (by omega) (by omega),
    squares_eq F (out_bound (by omega) (by omega) (by omega)) (out_bound (by omega) (by omega) (by omega)),
    squares_eq F (out_bound (by omega) (by omega) (by omega)) (out_bound (by omega) (by omega) (by omega))]
  obtain ⟨r1, r2⟩ := gap_range p1 q1 h2 h3
  have o1 := F.keeps _ (On.int 50 (out m (lowOf j a) (highOf j a) * out m (lowOf j a) (highOf j a) - out m (lowOf i a) (highOf i a) * out m (lowOf i a) (highOf i a)))
  have o2 := F.keeps _ (On.int 50 (out M (lowOf j a) (highOf j a) * out M (lowOf j a) (highOf j a) - out M (lowOf i a) (highOf i a) * out M (lowOf i a) (highOf i a)))
  refine ⟨side_near F (On.int _ _) (On.int _ _) ?_ ?_, .ite ((o1.vmin o2).vmin (On.int 50 0)) (o1.vmin o2), .ite ((o1.vmax o2).vmax (On.int 50 0)) (o1.vmax o2)⟩
  · rcases r1 with r | r | r
    · exact Or.inl (Rat.intCast_le_intCast.2 r)
    · exact Or.inr (Or.inl (Rat.intCast_le_intCast.2 r))
    · exact Or.inr (Or.inr ⟨⟨Rat.intCast_lt_intCast.2 (by omega), Rat.intCast_le_intCast.2 (by omega)⟩, by exact_mod_cast r.2.2.2.2⟩)
  · rcases r2 with r | r | r
    · exact Or.inl (Rat.intCast_le_intCast.2 r)
    · exact Or.inr (Or.inl (Rat.intCast_le_intCast.2 r))
    · exact Or.inr (Or.inr ⟨⟨Rat.intCast_lt_intCast.2 (by omega), Rat.intCast_le_intCast.2 (by omega)⟩, by exact_mod_cast r.2.2.2.2⟩)

theorem duelDepth_near (F : Floats) {y : Span} {i j : Nat} (hi : i < biomes) (hj : j < biomes) (hne : i ≠ j) {n m M : Int}
    (hy : y = ⟨m, M⟩) (h1 : -1000000 ≤ m) (h2 : m ≤ n) (h3 : n ≤ M) (h4 : M ≤ 1000000) :
    ∃ l h, (Near l h (gapDepth i j n : Int) ∧ On 50 l ∧ On 50 h) ∧ duelDepth F y i j = ⟨l, h, vmax (-l) h⟩ := by
  refine ⟨_, _, ?_, rfl⟩
  have hb : ∀ k < biomes, ∀ x : Int, -1000000 ≤ x ∧ x ≤ 1000000 → 0 ≤ outDepth k x ∧ outDepth k x ≤ 1012001 := by
    intro k hk x hx
    unfold outDepth; split
    · have a1 := out_bound (lo := 0) (hi := 0) hx (by omega) (by omega)
      have a2 := out_bound (lo := 10000) (hi := 10000) hx (by omega) (by omega)
      omega
    · rcases cave_depths k hk with h | h | h
      · omega
      · rw [h.1, h.2]; exact out_bound hx (by omega) (by omega)
      · rw [h.1, h.2]; exact out_bound hx (by omega) (by omega)
  rw [hy]
  dsimp only
  rw [outsideDepth_eq F hi (x := m) (by omega), outsideDepth_eq F hj (x := m) (by omega), outsideDepth_eq F hi (x := M) (by omega), outsideDepth_eq F hj (x := M) (by omega),
    squares_eq F (hb j hj m (by omega)) (hb i hi m (by omega)), squares_eq F (hb j hj M (by omega)) (hb i hi M (by omega))]
  obtain ⟨r1, r2⟩ := depth_range hi hj hne h2 h3
  have e1 : ((5000 : Int) : Rat) = 5000 := rfl
  have e2 : ((4999 : Int) : Rat) = 4999 := rfl
  have e0 : ((0 : Int) : Rat) = 0 := rfl
  have pk := fun v => peak_most hi hj hne v
  have o1 := F.keeps _ (On.int 50 (outDepth j m * outDepth j m - outDepth i m * outDepth i m))
  have o2 := F.keeps _ (On.int 50 (outDepth j M * outDepth j M - outDepth i M * outDepth i M))
  refine ⟨depth_near F (k := (peak i j : Rat)) (On.int _ _) (On.int _ _) Rat.intCast_pos.symm Rat.intCast_neg_iff.symm ?_ ?_ ?_ ?_, .ite (On.int _ _) (o1.vmin o2), .ite (On.int _ _) (o1.vmax o2)⟩
  · rcases r1 with r | r | r
    · exact Or.inl (Rat.intCast_le_intCast.2 r)
    · exact Or.inr (Or.inl (Rat.intCast_le_intCast.2 r))
    · exact Or.inr (Or.inr ⟨by exact_mod_cast r.1, ⟨by rw [← e1]; exact Rat.intCast_lt_intCast.2 r.2.1, by rw [← e2]; exact Rat.intCast_le_intCast.2 r.2.2.1⟩, Rat.intCast_le_intCast.2 r.2.2.2⟩)
  · rcases r2 with r | r | r
    · exact Or.inl (Rat.intCast_le_intCast.2 r)
    · exact Or.inr (Or.inl (Rat.intCast_le_intCast.2 r))
    · exact Or.inr (Or.inr ⟨by exact_mod_cast r.1, ⟨by rw [← e1]; exact Rat.intCast_lt_intCast.2 r.2.1, by rw [← e2]; exact Rat.intCast_le_intCast.2 r.2.2.1⟩, Rat.intCast_le_intCast.2 r.2.2.2⟩)
  · intro h
    have h : 0 < peak i j := by exact_mod_cast h
    exact ⟨Rat.intCast_le_intCast.2 ((pk m).1 h), Rat.intCast_le_intCast.2 ((pk M).1 h), Rat.intCast_le_intCast.2 ((pk n).1 h)⟩
  · intro h
    have h : peak i j < 0 := by exact_mod_cast h
    exact ⟨Rat.intCast_le_intCast.2 ((pk m).2 h), Rat.intCast_le_intCast.2 ((pk M).2 h), Rat.intCast_le_intCast.2 ((pk n).2 h)⟩

theorem sides_near (F : Floats) {y : Nat → Span} {i j : Nat} (n : Nat → Int) (ok : ∀ s ∈ sides i j, ∃ l h, (Near l h (gap s.l0 s.h0 s.l1 s.h1 (n s.axis) : Int) ∧ On 50 l ∧ On 50 h) ∧
      ∀ x, duelSide F y x s = ⟨F.add x.lo l, F.add x.hi h, F.add x.sum (vmax (-l) h)⟩) :
    ∀ (l : List Side), (∀ s ∈ l, s ∈ sides i j) → ∀ (x : Sums) (g : Int) (t e : Rat), x.Near g t e → x.sum ≤ t + e * t → tiny ≤ e → e + l.length * tiny ≤ 1 / 1000 →
      ∃ t', (l.foldl (duelSide F y) x).Near ((g + (l.map fun s => gap s.l0 s.h0 s.l1 s.h1 (n s.axis)).sum : Int) : Rat) t' (e + l.length * tiny)
  | [], _, x, g, t, e, h, _, _, _ => ⟨t, by
    rw [show e + (([] : List Side).length : Nat) * tiny = e by simp; grind]
    simpa using h⟩
  | s :: l, hl, x, g, t, e, h, h0, h1, h2 => by
    obtain ⟨lo, hi, h3, h4⟩ := ok s (hl s List.mem_cons_self)
    have hlen : (((s :: l).length : Nat) : Rat) = l.length + 1 := by simp
    have hpos : (0 : Rat) ≤ l.length := by exact_mod_cast Nat.zero_le _
    rw [hlen] at h2 ⊢
    have h2' : e ≤ 1 / 1000 := by unfold tiny at *; grind
    obtain ⟨h5, h6⟩ := Sums.near_add F h h1 h2' h3.1 h3.2.1 h3.2.2 h0
    have ih := sides_near F n ok l (fun s hs => hl s (List.mem_cons_of_mem _ hs)) (duelSide F y x s) (g + gap s.l0 s.h0 s.l1 s.h1 (n s.axis)) _ (e + tiny)
      (by rw [h4, Rat.intCast_add]; exact h5) (by rw [h4]; exact h6) (by unfold tiny at *; grind) (by unfold tiny at *; grind)
    obtain ⟨t', ih⟩ := ih
    refine ⟨t', ?_⟩
    rw [List.foldl_cons, List.map_cons, List.sum_cons, ← Int.add_assoc, show e + (l.length + 1) * tiny = e + tiny + l.length * tiny by unfold tiny; grind]
    exact ih

/-- **`contest` is right about two biomes.** For all climates in some ranges: when it says that biome `j` is further away
than biome `i`, then it is, and when it says that it is closer, then it is that -/
theorem duel_spec (F : Floats) {x : Nat → Span} {i j : Nat} (hi : i < biomes) (hj : j < biomes) (hne : i ≠ j) {np : NP}
    (hs : ∀ a, -1000000 ≤ np a ∧ np a ≤ 1000000) (hD : (x D).hasInt (np (place D))) (hx : ∀ s ∈ sides i j, (x s.axis).hasInt (np (place s.axis))) :
    ((duel F (fun a => cut (x a)) i j).lo > F.mul (duel F (fun a => cut (x a)) i j).sum millionth → distOf np i < distOf np j) ∧
    ((duel F (fun a => cut (x a)) i j).hi < -F.mul (duel F (fun a => cut (x a)) i j).sum millionth → distOf np j < distOf np i) := by
  have axis : ∀ s ∈ sides i j, s.axis < 5 ∧ s = ⟨s.axis, lowOf i s.axis, highOf i s.axis, lowOf j s.axis, highOf j s.axis⟩ := by
    intro s hs
    unfold sides at hs
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hs
    exact ⟨List.mem_range.1 (List.mem_filter.1 ha).1, rfl⟩
  have len : (sides i j).length ≤ 5 := by
    unfold sides; rw [List.length_map]; exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  obtain ⟨m, M, h0, h1, h2, h3, h4⟩ := cut_spec hD (hs _)
  obtain ⟨l, h, h5, h6⟩ := duelDepth_near F hi hj hne h0 h1 h2 h3 h4
  have ok : ∀ s ∈ sides i j, ∃ l h, (Near l h (gap s.l0 s.h0 s.l1 s.h1 (np (place s.axis)) : Int) ∧ On 50 l ∧ On 50 h) ∧
      ∀ z, duelSide F (fun a => cut (x a)) z s = ⟨F.add z.lo l, F.add z.hi h, F.add z.sum (vmax (-l) h)⟩ := by
    intro s hm
    obtain ⟨ha, e⟩ := axis s hm
    obtain ⟨m, M, h0, h1, h2, h3, h4⟩ := cut_spec (hx s hm) (hs _)
    obtain ⟨l, h, h5, h6⟩ := duelSide_near F (y := fun a => cut (x a)) hi hj ha h0 h1 h2 h3 h4
    rw [e]
    exact ⟨l, h, h5, h6⟩
  have start : (duelDepth F (cut (x D)) i j).Near (gapDepth i j (np (place D)) : Int) (vmax (-l) h) tiny ∧
      (duelDepth F (cut (x D)) i j).sum ≤ vmax (-l) h + tiny * vmax (-l) h := by
    rw [h6]
    obtain ⟨⟨n1, n2⟩, c1, c2⟩ := h5
    have cm := c1.neg.vmax c2
    have m1 : -l ≤ vmax (-l) h := by unfold vmax; split <;> grind
    have m2 : h ≤ vmax (-l) h := by unfold vmax; split <;> grind
    generalize vmax (-l) h = mm at *
    unfold tiny at *
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, c1, c2, cm⟩, ?_⟩
    all_goals (try dsimp only)
    all_goals grind
  have lenR : ((sides i j).length : Rat) ≤ 5 := by exact_mod_cast len
  obtain ⟨t, ht⟩ := sides_near F (fun a => np (place a)) ok (sides i j) (fun _ h => h) _ _ _ _ start.1 start.2 (Rat.le_refl) (by unfold tiny; grind)
  rw [← distOf_sub np hi hj] at ht
  rw [show duel F (fun a => cut (x a)) i j = (sides i j).foldl (duelSide F fun a => cut (x a)) (duelDepth F (cut (x D)) i j) from rfl]
  generalize (sides i j).foldl (duelSide F fun a => cut (x a)) (duelDepth F (cut (x D)) i j) = z at ht
  obtain ⟨a1, a2, a3, a4, a5, a6, _, _, c3⟩ := ht
  have he : (tiny + (sides i j).length * tiny) * t ≤ 6 * tiny * t := Rat.mul_le_mul_of_nonneg_right (by unfold tiny; grind) a6
  have len0 : (0 : Rat) ≤ (sides i j).length := by exact_mod_cast Nat.zero_le _
  have he0 : 0 ≤ (tiny + (sides i j).length * tiny) * t := Rat.mul_nonneg (by unfold tiny; grind) a6
  generalize (tiny + (sides i j).length * tiny) * t = et at *
  have cz : On 100 (z.sum * millionth) := by
    obtain ⟨n, hn⟩ := c3
    refine ⟨n * 8796093 * 128, ?_⟩
    have e1 : ((2 ^ 100 : Nat) : Rat) = (2 ^ 50 : Nat) * 1125899906842624 := by decide +kernel
    rw [show ((n * 8796093 * 128 : Int) : Rat) = n * 8796093 * 128 by push_cast; rfl, ← hn, e1]
    unfold millionth
    generalize ((2 ^ 50 : Nat) : Rat) = u
    grind
  have r := F.pos (z.sum * millionth) cz (by unfold millionth tiny at *; grind)
  unfold Floats.mul
  generalize F.round (z.sum * millionth) = lim at *
  unfold millionth tiny at *
  constructor
  · intro hw
    have : (0 : Rat) < ((distOf np j - distOf np i : Int) : Rat) := by grind
    have := Rat.intCast_pos.1 this
    omega
  · intro hw
    have : ((distOf np j - distOf np i : Int) : Rat) < 0 := by grind
    have := Rat.intCast_neg_iff.1 this
    omega

/-- what `contest` says about the biomes in `against` holds for every climate in the ranges `x` -/
theorem contest_spec (F : Floats) {x : Nat → Span} {i : Nat} (hi : i < biomes) (against : Nat → Bool) {np : NP}
    (hs : ∀ a, -1000000 ≤ np a ∧ np a ≤ 1000000) (hD : (x D).hasInt (np (place D)))
    (hx : ∀ j < biomes, against j = true → j ≠ i → ∀ s ∈ sides i j, (x s.axis).hasInt (np (place s.axis))) :
    ((contest F x i against).win = true → ∀ j < biomes, against j = true → j ≠ i → distOf np i < distOf np j) ∧
    ((contest F x i against).lose = true → ∃ j < biomes, j ≠ i ∧ distOf np j < distOf np i) ∧
    (∀ j < biomes, against j = true → (contest F x i against).more j = false → j ≠ i → distOf np i < distOf np j) := by
  have more : ∀ j < biomes, against j = true → (contest F x i against).more j = false → j ≠ i → distOf np i < distOf np j := by
    intro j hj ha h hne
    unfold contest at h
    simp only [ha, Bool.true_and, Bool.and_eq_false_iff, bne_eq_false_iff_eq, Bool.not_eq_false', decide_eq_true_eq] at h
    exact (duel_spec F hi hj (Ne.symm hne) hs hD (hx j hj ha hne)).1 (h.resolve_left hne)
  refine ⟨fun h j hj ha hne => ?_, fun h => ?_, more⟩
  · unfold contest at h
    dsimp only at h
    rw [List.all_eq_true] at h
    have := h j (List.mem_range.2 hj)
    rw [Bool.not_eq_true'] at this
    exact more j hj ha this hne
  · unfold contest at h
    dsimp only at h
    rw [List.any_eq_true] at h
    obtain ⟨j, hj, h⟩ := h
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
    have hj := List.mem_range.1 hj
    exact ⟨j, hj, h.1.2, (duel_spec F hi hj (Ne.symm h.1.2) hs hD (hx j hj h.1.1 h.1.2)).2 h.2⟩

/-! ## Biomes in the air -/

/-- Where there are no caves (`t->depth` is 0 in `target_init`): the depth is at most -2, and under -10000 where weirdness
is over 1.25. Weirdness is never over 3.2, the most that its octaves can add up to is 2.97 -/
def NoCaves (np : NP) : Prop :=
  np (place D) ≤ -2 ∧ (np (place W) > 12500 ∨ np (place W) < -12500 → np (place D) ≤ -10000) ∧ -32000 ≤ np (place W) ∧ np (place W) ≤ 32000

theorem surface_wins {np : NP} (h : NoCaves np) : ∀ c ∈ caves, surfaceDist np < c.dist np := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have inside : ∀ c ∈ caves, (∀ a < 4, (ends a).1 ≤ c.lo a ∧ c.hi a ≤ (ends a).2) ∧ -11000 ≤ c.lo W ∧ c.hi W ≤ 11000 ∧ 2000 ≤ c.lo D := by decide +kernel
  intro c hc
  obtain ⟨g1, g2, g3, g4⟩ := inside c hc
  have ends_le : ∀ a < 5, (ends a).1 ≤ (ends a).2 := by decide +kernel
  have hW : (ends W).1 = -10000 ∧ (ends W).2 = 10000 := by decide +kernel
  have hle := caves_proper c hc
  have ax : ∀ a < 4, far (np (place a)) (ends a).1 (ends a).2 ≤ far (np (place a)) (c.lo a) (c.hi a) := by
    intro a ha
    rw [far_eq (ends_le a (by omega)), far_eq (hle a (by omega))]
    exact square_mono (out_nonneg _ _ _) (out_mono (g1 a ha).1 (g1 a ha).2 (hle a (by omega)))
  have a0 := ax T (by decide); have a1 := ax H (by decide); have a2 := ax C (by decide); have a3 := ax E (by decide)
  have a4 : far (np (place W)) (-11000) 11000 ≤ far (np (place W)) (c.lo W) (c.hi W) := by
    rw [far_eq (by omega), far_eq (hle W (by decide))]
    exact square_mono (out_nonneg _ _ _) (out_mono g2 g3 (hle W (by decide)))
  have a5 : (2000 - np (place D)) * (2000 - np (place D)) ≤ far (np (place D)) (c.lo D) (c.hi D) := by
    unfold far
    rw [ite_eq_left (by omega)]
    exact square_mono (by omega) (by omega)
  unfold surfaceDist Cave.dist
  dsimp only
  rw [hW.1, hW.2, ite_eq_left (show np (place D) < 5000 by omega)]
  generalize np (place D) = d at *
  generalize np (place W) = w at *
  have a6 : far d 0 0 = d * d := by unfold far; rw [ite_eq_left (by omega)]; grind
  have a7 : (2000 - d) * (2000 - d) = d * d - 4000 * d + 4000000 := by grind
  have a8 : far w (-10000) 10000 - far w (-11000) 11000 < 4000000 - 4000 * d := by
    have e1 : ∀ x : Int, (x - 10000 + 1) * (x - 10000 + 1) = x * x - 19998 * x + 99980001 := by intro x; grind
    have e2 : ∀ x : Int, (x - 11000 + 1) * (x - 11000 + 1) = x * x - 21998 * x + 120978001 := by intro x; grind
    have e3 : ∀ x : Int, (-10000 - x) * (-10000 - x) = x * x + 20000 * x + 100000000 := by intro x; grind
    have e4 : ∀ x : Int, (-11000 - x) * (-11000 - x) = x * x + 22000 * x + 121000000 := by intro x; grind
    by_cases c1 : w ≥ 11000
    · unfold far; rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; dsimp only
      rw [e1, e2]; omega
    by_cases c2 : w ≥ 10000
    · unfold far; rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; dsimp only
      have := square_mono (a := w - 10000 + 1) (b := 1000) (by omega) (by omega); omega
    by_cases c3 : w < -11000
    · unfold far; rw [ite_eq_left (by omega), ite_eq_left (by omega)]; dsimp only
      rw [e3, e4]; omega
    by_cases c4 : w < -10000
    · unfold far; rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; dsimp only
      have := square_mono (a := -10000 - w) (b := 1000) (by omega) (by omega); omega
    · unfold far; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; dsimp only
      omega
  omega

/-- **No caves in the air.** Where `target_init` says so, the surface biome is what the game would find -/
theorem no_caves {np : NP} (hs : Small np) (h : NoCaves np) : closestBiome np false = climateToBiome np := by
  rw [← closest_eq hs]
  unfold closestBiome
  have hw := surface_wins h
  have : ∀ l : List Cave, (∀ c ∈ l, surfaceDist np < c.dist np) → l.foldl (Best.next np) ⟨surfaceDist np, false, surface np⟩ = ⟨surfaceDist np, false, surface np⟩ := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons c l ih =>
      intro hl
      have := hl c List.mem_cons_self
      rw [List.foldl_cons, show Best.next np ⟨surfaceDist np, false, surface np⟩ c = ⟨surfaceDist np, false, surface np⟩ by
        unfold Best.next; dsimp only; rw [ite_eq_right (by omega), ite_eq_right (by omega)]]
      exact ih fun d hd => hl d (List.mem_cons_of_mem _ hd)
  dsimp only
  rw [this caves hw]
  simp

end MeasureProof
