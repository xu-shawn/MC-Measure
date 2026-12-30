import MeasureProof.Game

/-! # Sums of octaves

`Est` has the most that a number can be and how far it can be off, and `estSum` calculates that for a sum. So a bound for a climate value is a calculation
with the amplitudes and frequencies, which Tables.lean has from the C code. -/

namespace MeasureProof

/-- `m`: the most a number can be, `e`: how far it can be off -/
structure Est where
  m : Rat
  e : Rat

/-- `x` should be `X` -/
structure Est.Of (s : Est) (x X : Rat) : Prop where
  most : ab X ≤ s.m
  off : ab (x - X) ≤ s.e

theorem Est.Of.m0 {s : Est} {x X : Rat} (h : s.Of x X) : 0 ≤ s.m := Rat.le_trans (ab_nonneg _) h.most
theorem Est.Of.e0 {s : Est} {x X : Rat} (h : s.Of x X) : 0 ≤ s.e := Rat.le_trans (ab_nonneg _) h.off
theorem Est.Of.abs {s : Est} {x X : Rat} (h : s.Of x X) : ab x ≤ s.m + s.e := by
  have := ab_add X (x - X); rw [show X + (x - X) = x by grind] at this; have := h.most; have := h.off; grind

/-- a number that is rounded to a float -/
def Est.round (s : Est) : Est := ⟨s.m, s.e + (u * (s.m + s.e) + speck)⟩
theorem Est.Of.wide {s : Est} {x X r : Rat} (h : s.Of x X) (hr : r = x ∨ Rounds x r) (hs : s.m + s.e ≤ 16777216) : s.round.Of r X := by
  refine ⟨h.most, ?_⟩
  have a := h.abs
  have b := near_of_exact hr (Rat.le_trans a hs)
  have c := Rat.mul_le_mul_of_nonneg_left a (Rat.le_of_lt u_pos)
  have := ab_via r x X; have := h.off; unfold Est.round; dsimp only; grind

theorem Est.Of.round {s : Est} {x X r : Rat} (h : s.Of x X) (hr : r = x ∨ Rounds x r) (hs : s.m + s.e ≤ 1048576) : s.round.Of r X := h.wide hr (by grind)

theorem Est.round_ge {s : Est} (h : 0 ≤ s.m) (k : 0 ≤ s.e) : s.m + s.e ≤ s.round.m + s.round.e := by
  have : 0 ≤ speck := by decide +kernel
  have := Rat.mul_nonneg (Rat.le_of_lt u_pos) (Rat.add_nonneg h k)
  unfold Est.round; dsimp only; grind

/-- a sum before it is rounded, and a sum of floats -/
def Est.plus (s t : Est) : Est := ⟨s.m + t.m, s.e + t.e⟩
theorem Est.Of.plus {s t : Est} {x X y Y : Rat} (h : s.Of x X) (k : t.Of y Y) : (s.plus t).Of (x + y) (X + Y) := by
  refine ⟨?_, ?_⟩ <;> unfold Est.plus <;> dsimp only
  · have := ab_add X Y; have := h.most; have := k.most; grind
  · have := ab_add (x - X) (y - Y); have := h.off; have := k.off; rw [show x + y - (X + Y) = x - X + (y - Y) by grind]; grind
def Est.add (s t : Est) : Est := (s.plus t).round
theorem Est.Of.add {s t : Est} {x X y Y r : Rat} (h : s.Of x X) (k : t.Of y Y) (hr : Rounds (x + y) r) (hs : (s.plus t).m + (s.plus t).e ≤ 1048576) :
    (s.add t).Of r (X + Y) := (h.plus k).round (Or.inr hr) hs

/-- a product with a number `c` that is exact -/
def Est.times (s : Est) (c : Rat) : Est := ⟨ab c * s.m, ab c * s.e⟩
theorem Est.Of.times {s : Est} {x X : Rat} (h : s.Of x X) (c : Rat) : (s.times c).Of (c * x) (c * X) := by
  refine ⟨?_, ?_⟩ <;> unfold Est.times <;> dsimp only
  · rw [ab_mul]; exact Rat.mul_le_mul_of_nonneg_left h.most (ab_nonneg c)
  · rw [show c * x - c * X = c * (x - X) by grind, ab_mul]; exact Rat.mul_le_mul_of_nonneg_left h.off (ab_nonneg c)

theorem Est.Of.more {s t : Est} {x X : Rat} (h : s.Of x X) (hm : s.m ≤ t.m) (he : s.e ≤ t.e) : t.Of x X := ⟨Rat.le_trans h.most hm, Rat.le_trans h.off he⟩

/-- the sum of the first `n` -/
def estSum (t : Nat → Est) : Nat → Est
  | 0 => ⟨0, 0⟩
  | n + 1 => (estSum t n).add (t n)

theorem add_le {a b c d : Rat} (h : a ≤ b) (k : c ≤ d) : a + c ≤ b + d := by grind

/-- they are all numbers that can be a bound, and the sum is one that can be calculated with -/
structure Fine (t : Nat → Est) (n : Nat) : Prop where
  pos : ∀ i < n, 0 ≤ (t i).m ∧ 0 ≤ (t i).e
  most : (estSum t n).m + (estSum t n).e ≤ 1048576

theorem Est.add_ge {s t : Est} (h : 0 ≤ s.m ∧ 0 ≤ s.e) (k : 0 ≤ t.m ∧ 0 ≤ t.e) :
    s.m ≤ (s.add t).m ∧ s.e ≤ (s.add t).e ∧ (s.plus t).m + (s.plus t).e ≤ (s.add t).m + (s.add t).e := by
  have : 0 ≤ speck := by decide +kernel
  have := Rat.mul_nonneg (Rat.le_of_lt u_pos) (show 0 ≤ (s.plus t).m + (s.plus t).e by unfold Est.plus; dsimp only; grind)
  unfold Est.add Est.round
  refine ⟨?_, ?_, ?_⟩ <;> dsimp only
  · unfold Est.plus; dsimp only; grind
  · have : s.e ≤ (s.plus t).e := by unfold Est.plus; dsimp only; grind
    grind
  · grind

theorem estSum_pos {t : Nat → Est} {n : Nat} (h : ∀ i < n, 0 ≤ (t i).m ∧ 0 ≤ (t i).e) : 0 ≤ (estSum t n).m ∧ 0 ≤ (estSum t n).e := by
  induction n with
  | zero => exact ⟨Rat.le_refl, Rat.le_refl⟩
  | succ n ih =>
    have a := ih fun i hi => h i (by omega)
    have := Est.add_ge a (h n (by omega)); unfold estSum; grind

theorem Fine.less {t : Nat → Est} {n : Nat} (h : Fine t n) : ∀ {i : Nat}, i ≤ n → Fine t i := by
  induction n with
  | zero => intro i hi; rw [show i = 0 by omega]; exact h
  | succ n ih =>
    intro i hi
    rcases (by omega : i ≤ n ∨ i = n + 1) with h1 | h1
    · refine ih ⟨fun i hi => h.pos i (by omega), ?_⟩ h1
      have a := Est.add_ge (s := estSum t n) (estSum_pos fun i hi => h.pos i (by omega)) (h.pos n (by omega))
      exact Rat.le_trans (add_le a.1 a.2.1) h.most
    · rw [h1]; exact h

/-- one more number -/
theorem Fine.step {t : Nat → Est} {n i : Nat} (h : Fine t n) (hi : i < n) {x r y : Rat} {X : Nat → Rat} (hx : (estSum t i).Of x (sum i X)) (hy : (t i).Of y (X i))
    (hr : Rounds (x + y) r) : (estSum t (i + 1)).Of r (sum (i + 1) X) := by
  refine hx.add hy hr ?_
  have h1 := h.less (i := i) (by omega); have h2 := (h.less (i := i + 1) hi).most
  have := Est.add_ge (estSum_pos h1.pos) (h.pos i hi)
  change ((estSum t i).add (t i)).m + ((estSum t i).add (t i)).e ≤ _ at h2; grind

/-- for the kernel -/
def fineB (t : Nat → Est) (n : Nat) : Bool := (List.range n).all (fun i => decide (0 ≤ (t i).m) && decide (0 ≤ (t i).e)) && decide ((estSum t n).m + (estSum t n).e ≤ 1048576)
theorem fine_of {t : Nat → Est} {n : Nat} (h : fineB t n = true) : Fine t n := by
  unfold fineB at h
  rw [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨fun i hi => by have := h.1 i (List.mem_range.2 hi); rwa [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at this, h.2⟩

/-! ## `sampleDoublePerlinf` -/

/-- the numbers of an octave that are the same in every world: `lacunarity` and `bn->amp` in cubiomes, and `f` and the amplitude that `octave_init` or
`shift_init` get for each half -/
structure Pitch where
  lac : Rat
  ampf : Rat
  f0 : Rat
  f1 : Rat
  amp : Rat

/-- the frequency of octave `i`, as they are counted in fast.c -/
def freq (o : Nat → Pitch) (i : Nat) : Rat := if i % 2 = 0 then (o (i / 2)).f0 else (o (i / 2)).f1

/-- the part of a noise in the rounding, for a place that is off by `r` in lattice cells and up to `b` -/
def noiseOff (r b : Rat) : Rat := 117 * u + 13 / 2 * (r + (b + 257) * u2 + halfUnit) + 17 / 2 * halfUnit

/-- how far a place `x f` is off as a double, if `x` is up to `b` and off by `e`, and `f` by `d` -/
def scaleOff (f b e d : Rat) : Rat := f * e + b * d + (b * (f + d) + 1) * u2

/-- a noise with its amplitude in `sampleDoublePerlinf`. `c` is what the sum is multiplied with in the end, `b` and `e` like in `scaleOff` -/
def gameTerm (c b e : Rat) (o : Nat → Pitch) (i : Nat) : Est :=
  let p := o (i / 2)
  let d := if i % 2 = 0 then 0 else ab (p.lac * ratio - p.f1) + (p.lac * ratio + 1) * u2
  let n := noiseOff (scaleOff (freq o i) b e d) (b * (freq o i + d) + 1)
  let k := p.amp / c
  Est.round ⟨k * perlinMax, p.ampf * n + ab (p.ampf - k) * perlinMax⟩

theorem scale_off {x X f g b e d r : Rat} (hx : ab x ≤ b) (he : ab (x - X) ≤ e) (hd : ab (g - f) ≤ d) (hf : 0 ≤ f) (h : Rounds2 (x * g) r) :
    ab (r - f * X) ≤ scaleOff f b e d ∧ ab r ≤ b * (f + d) + (b * (f + d) + 1) * u2 := by
  have b0 := Rat.le_trans (ab_nonneg _) hx
  have g1 : ab g ≤ f + d := by have := ab_add f (g - f); rw [show f + (g - f) = g by grind, ab_of_nonneg hf] at this; grind
  have a := ab_mul_le hx g1
  have h1 := near2 h a
  have h2 := ab_mul_le hx hd
  have h3 : ab (f * (x - X)) ≤ f * e := by rw [ab_mul_nonneg hf]; exact Rat.mul_le_mul_of_nonneg_left he hf
  have h4 := ab_add (x * (g - f)) (f * (x - X)); rw [show x * (g - f) + f * (x - X) = x * g - f * X by grind] at h4
  have h5 := ab_via r (x * g) (f * X)
  have h6 := ab_add (x * g) (r - x * g); rw [show x * g + (r - x * g) = r by grind] at h6
  unfold scaleOff; constructor <;> grind

/-- the constants fit to each other -/
structure Pitch.Ok (p : Pitch) (b : Rat) : Prop where
  same : p.lac = p.f0
  f0 : 0 ≤ p.f0
  f1 : 0 ≤ p.f1
  small : b * (p.f0 + 1 / 1000000) + 2 ≤ 16777215 ∧ b * (p.f1 + 1 / 1000000) + 2 ≤ 16777215
  amp : 0 ≤ p.amp ∧ p.amp ≤ 10000
  ampf : 0 ≤ p.ampf ∧ p.ampf ≤ 10000
  half : ab (p.lac * ratio - p.f1) + (p.lac * ratio + 1) * u2 ≤ 1 / 1000000

/-- how far the frequency of octave `i` is off in cubiomes -/
def freqOff (o : Nat → Pitch) (i : Nat) : Rat := if i % 2 = 0 then 0 else ab ((o (i / 2)).lac * ratio - (o (i / 2)).f1) + ((o (i / 2)).lac * ratio + 1) * u2

theorem div_pos {a c : Rat} (h : 0 ≤ a) (hc : 0 < c) : 0 ≤ a / c := by
  rw [Rat.div_def]; exact Rat.mul_nonneg h (Rat.le_of_lt (Rat.inv_pos.2 hc))

theorem game_term {c b e : Rat} {o : Nat → Pitch} {i : Nat} {v V t : Rat} (hc : 0 < c) (h : (o (i / 2)).Ok b)
    (hv : ab (v - V) ≤ noiseOff (scaleOff (freq o i) b e (freqOff o i)) (b * (freq o i + freqOff o i) + 1)) (hV : ab V ≤ perlinMax)
    (ht : t = (o (i / 2)).ampf * v ∨ Rounds ((o (i / 2)).ampf * v) t) (hs : (gameTerm c b e o i).m + (gameTerm c b e o i).e ≤ 1048576) :
    (gameTerm c b e o i).Of t ((o (i / 2)).amp / c * V) := by
  have k0 : 0 ≤ (o (i / 2)).amp / c := div_pos h.amp.1 hc
  have a0 := h.ampf.1
  have base : Est.Of ⟨(o (i / 2)).amp / c * perlinMax, (o (i / 2)).ampf * noiseOff (scaleOff (freq o i) b e (freqOff o i)) (b * (freq o i + freqOff o i) + 1) +
      ab ((o (i / 2)).ampf - (o (i / 2)).amp / c) * perlinMax⟩ ((o (i / 2)).ampf * v) ((o (i / 2)).amp / c * V) := by
    refine ⟨?_, ?_⟩ <;> dsimp only
    · rw [ab_mul_nonneg k0]; exact Rat.mul_le_mul_of_nonneg_left hV k0
    · generalize (o (i / 2)).amp / c = k at *
      rw [show (o (i / 2)).ampf * v - k * V = (o (i / 2)).ampf * (v - V) + ((o (i / 2)).ampf - k) * V by grind]
      have a1 := ab_add ((o (i / 2)).ampf * (v - V)) (((o (i / 2)).ampf - k) * V)
      have a2 := Rat.mul_le_mul_of_nonneg_left hv a0
      have a3 := ab_mul_le (Rat.le_refl (a := ab ((o (i / 2)).ampf - k))) hV
      rw [ab_mul_nonneg a0] at a1; grind
  exact base.round ht (Rat.le_trans (Est.round_ge base.m0 base.e0) hs)

theorem estSum_ge {t : Nat → Est} {n i : Nat} (h : Fine t n) (hi : i < n) : (t i).m + (t i).e ≤ 1048576 := by
  have h1 := h.less (i := i) (by omega); have h2 := (h.less (i := i + 1) hi).most
  have a := estSum_pos h1.pos
  have := Est.add_ge a (h.pos i hi)
  change ((estSum t i).add (t i)).m + ((estSum t i).add (t i)).e ≤ _ at h2
  have : (t i).m + (t i).e ≤ ((estSum t i).plus (t i)).m + ((estSum t i).plus (t i)).e := by unfold Est.plus; dsimp only; grind
  grind

/-- **The sum of a climate noise in cubiomes.** `E p f` is the exact value of a noise with the frequency `f` -/
theorem double_off {x y z b e c : Rat} {o : Nat → Pitch} {q : Nat → Pair2} {n : Nat} {r : Rat} (hc : 0 < c) (ho : ∀ j < n, (o j).Ok b)
    (hq : ∀ j < n, (q j).f = (o j).lac ∧ (q j).amp = (o j).ampf ∧ (q j).p.Ok ∧ (q j).q.Ok) (E : Perlin → Rat → Rat)
    (H : ∀ p : Perlin, p.Ok → ∀ f g d : Rat, 0 ≤ f → ab (g - f) ≤ d → b * (f + d) + 1 ≤ 16777215 → ∀ x' y' z' v, all.mul2 x g x' → all.mul2 y g y' → all.mul2 z g z' →
      samplePerlinf all p x' y' z' v → ab (v - E p f) ≤ noiseOff (scaleOff f b e d) (b * (f + d) + 1)) (HE : ∀ p f, ab (E p f) ≤ perlinMax) (b0 : 0 ≤ b)
    (hf : Fine (gameTerm c b e o) (2 * n)) (h : doublePerlinf all q n x y z r) :
    (estSum (gameTerm c b e o) (2 * n)).Of r (sum (2 * n) fun i => (o (i / 2)).amp / c * E (if i % 2 = 0 then (q (i / 2)).p else (q (i / 2)).q) (freq o i)) := by
  refine loop_spec (P := fun j v => (estSum (gameTerm c b e o) (2 * j)).Of v (sum (2 * j) fun i => (o (i / 2)).amp / c * E (if i % 2 = 0 then (q (i / 2)).p else (q (i / 2)).q) (freq o i)))
    ⟨by show ab 0 ≤ 0; decide +kernel, by show ab (0 - 0) ≤ 0; decide +kernel⟩ (fun j hj s r hs hr => ?_) h
  obtain ⟨g, h1, x0, h2, y0, h3, z0, h4, v0, h5, t0, h6, s1, h7, x1, h8, y1, h9, z1, h10, v1, h11, t1, h12, h13⟩ := hr
  obtain ⟨q1, q2, q3, q4⟩ := hq j hj
  have O := ho j hj
  have e0 : 2 * j / 2 = j := by omega
  have e1 : (2 * j + 1) / 2 = j := by omega
  have m0 : 2 * j % 2 = 0 := by omega
  have m1 : ¬ (2 * j + 1) % 2 = 0 := by omega
  have o0 : (o (2 * j / 2)).Ok b := by rw [e0]; exact O
  have o1 : (o ((2 * j + 1) / 2)).Ok b := by rw [e1]; exact O
  have f0 : freq o (2 * j) = (o j).f0 := by unfold freq; rw [ite_eq_left m0, e0]
  have f1 : freq o (2 * j + 1) = (o j).f1 := by unfold freq; rw [ite_eq_right m1, e1]
  have d0 : freqOff o (2 * j) = 0 := by unfold freqOff; rw [ite_eq_left m0]
  have d1 : ab (g - (o j).f1) ≤ freqOff o (2 * j + 1) := by
    unfold freqOff; rw [ite_eq_right m1, e1]
    rw [q1] at h1
    have r0 : 0 ≤ ratio := by decide +kernel
    have l0 : 0 ≤ (o j).lac := by rw [O.same]; exact O.f0
    have a := near2 h1.1 (b := (o j).lac * ratio) (by rw [ab_of_nonneg (Rat.mul_nonneg l0 r0)]; exact Rat.le_refl)
    have := ab_via g ((o j).lac * ratio) (o j).f1; grind
  have gf : ab ((o j).lac - (o j).f0) ≤ 0 := by rw [O.same, show (o j).f0 - (o j).f0 = 0 by grind, ab_zero]; exact Rat.le_refl
  have tiny : ab ((o j).lac * ratio - (o j).f1) + ((o j).lac * ratio + 1) * u2 ≤ 1 / 1000000 := O.half
  have d1' : freqOff o (2 * j + 1) = ab ((o j).lac * ratio - (o j).f1) + ((o j).lac * ratio + 1) * u2 := by unfold freqOff; rw [ite_eq_right m1, e1]
  have bt := Rat.mul_le_mul_of_nonneg_left tiny b0
  have sm := O.small
  have v0' := H _ q3 (o j).f0 (o j).lac 0 O.f0 gf (by have := Rat.mul_nonneg b0 (show (0 : Rat) ≤ 1 / 1000000 by decide +kernel); grind) x0 y0 z0 v0 (by rw [← q1]; exact h2) (by rw [← q1]; exact h3)
    (by rw [← q1]; exact h4) h5
  have v1' := H _ q4 (o j).f1 g (freqOff o (2 * j + 1)) O.f1 d1 (by rw [d1']; grind) x1 y1 z1 v1 h8 h9 h10 h11
  have T0 := game_term (c := c) (b := b) (e := e) (o := o) (i := 2 * j) (V := E (q j).p (o j).f0) hc o0 (by rw [f0, d0]; exact v0') (HE _ _) (by rw [e0, ← q2]; exact h6) (estSum_ge hf (by omega))
  have T1 := game_term (c := c) (b := b) (e := e) (o := o) (i := 2 * j + 1) (V := E (q j).q (o j).f1) hc o1 (by rw [f1]; exact v1') (HE _ _) (by rw [e1, ← q2]; exact h12)
    (estSum_ge hf (by omega))
  have S1 := hf.step (i := 2 * j) (by omega) hs (y := t0) (by rw [ite_eq_left m0, f0]; rw [e0] at T0 ⊢; exact T0) h7.near
  exact hf.step (i := 2 * j + 1) (by omega) S1 (y := t1) (by rw [ite_eq_right m1, f1]; rw [e1] at T1 ⊢; exact T1) h13.near

end MeasureProof
