import MeasureProof.Curves

/-! # The two outer splines of the terrain

They are the same for continentalness and for erosion: between two points `a` and `b` they go to `a + S (b - a)`, where `S` goes up from 0 to 1. `smooth` is
that without rounding. Here is how far cubiomes can be from it, and how much it changes with `x` and with the values at its points. -/

namespace MeasureProof

/-- a point of a spline: where it is, and the number of its curve or of its spline over erosion -/
abbrev Point := Rat × Nat

def ease (k : Rat) : Rat := k * k * (3 - 2 * k)
def clamp (k : Rat) : Rat := if k ≤ 0 then 0 else if 1 ≤ k then 1 else k
def ramp (V : Nat → Rat) (p q : Point) (x : Rat) : Rat := V p.2 + ease (clamp ((x - p.1) / (q.1 - p.1))) * (V q.2 - V p.2)

/-- **An outer spline without rounding**, `V` are the values at its points -/
def smooth (V : Nat → Rat) (x : Rat) : List Point → Rat
  | [] => 0
  | [p] => V p.2
  | p :: q :: l => if x ≤ q.1 then ramp V p q x else smooth V x (q :: l)

def rising : List Point → Bool
  | p :: q :: l => decide (p.1 < q.1) && rising (q :: l)
  | _ => true

theorem clamp_range (k : Rat) : 0 ≤ clamp k ∧ clamp k ≤ 1 := by unfold clamp; split <;> (try split) <;> constructor <;> grind
theorem clamp_same {k : Rat} (h : 0 ≤ k ∧ k ≤ 1) : clamp k = k := by unfold clamp; split <;> (try split) <;> grind
theorem ease_range {k : Rat} (h : 0 ≤ k ∧ k ≤ 1) : 0 ≤ ease k ∧ ease k ≤ 1 := by
  refine ⟨Rat.mul_nonneg (sq_nonneg k) (by grind), ?_⟩
  have := Rat.mul_nonneg (sq_nonneg (1 - k)) (show 0 ≤ 1 + 2 * k by grind); unfold ease; grind
theorem ease_up {j k : Rat} (h0 : 0 ≤ j) (h : j ≤ k) (h1 : k ≤ 1) : 0 ≤ ease k - ease j ∧ ease k - ease j ≤ 3 / 2 * (k - j) := by
  have e : ease k - ease j = (k - j) * (3 * (k + j) - 2 * (k * k + k * j + j * j)) := by unfold ease; grind
  have a : 0 ≤ 3 * (k + j) - 2 * (k * k + k * j + j * j) := by
    have := Rat.mul_nonneg (show 0 ≤ k by grind) (show 0 ≤ 1 - k by grind); have := Rat.mul_nonneg h0 (show 0 ≤ 1 - j by grind)
    have := Rat.mul_nonneg h0 (show 0 ≤ 1 - k by grind); have := Rat.mul_nonneg (show 0 ≤ k by grind) (show 0 ≤ 1 - j by grind); grind
  have b : 3 * (k + j) - 2 * (k * k + k * j + j * j) ≤ 3 / 2 := by
    have := sq_nonneg (k + j - 1); have := sq_nonneg (k - j); grind
  rw [e]
  refine ⟨Rat.mul_nonneg (by grind) a, ?_⟩
  have := Rat.mul_le_mul_of_nonneg_left b (show 0 ≤ k - j by grind); grind

theorem ramp_low {V : Nat → Rat} {p q : Point} {x : Rat} (h : p.1 < q.1) (hx : x ≤ p.1) : ramp V p q x = V p.2 := by
  have : (x - p.1) / (q.1 - p.1) ≤ 0 := Rat.le_of_mul_le_mul_right (c := q.1 - p.1) (by rw [Rat.div_mul_cancel (by grind)]; grind) (by grind)
  unfold ramp clamp; rw [ite_eq_left this]; unfold ease; grind
theorem ramp_high {V : Nat → Rat} {p q : Point} {x : Rat} (h : p.1 < q.1) (hx : q.1 ≤ x) : ramp V p q x = V q.2 := by
  have : 1 ≤ (x - p.1) / (q.1 - p.1) := Rat.le_of_mul_le_mul_right (c := q.1 - p.1) (by rw [Rat.div_mul_cancel (by grind)]; grind) (by grind)
  unfold ramp clamp; rw [ite_eq_right (by grind), ite_eq_left this]; unfold ease; grind

theorem smooth_low {V : Nat → Rat} {x : Rat} {p : Point} {l : List Point} (h : rising (p :: l) = true) (hx : x ≤ p.1) : smooth V x (p :: l) = V p.2 := by
  cases l with
  | nil => rfl
  | cons q l =>
    unfold rising at h; rw [Bool.and_eq_true, decide_eq_true_eq] at h
    unfold smooth; rw [ite_eq_left (by grind)]; exact ramp_low h.1 hx

/-- after the second point the first one doesn't matter any more -/
theorem smooth_skip {V : Nat → Rat} {x : Rat} {p q : Point} {l : List Point} (h : rising (p :: q :: l) = true) (hx : q.1 ≤ x) : smooth V x (p :: q :: l) = smooth V x (q :: l) := by
  unfold rising at h; rw [Bool.and_eq_true, decide_eq_true_eq] at h
  show (if x ≤ q.1 then ramp V p q x else smooth V x (q :: l)) = _
  split
  · rename_i h1
    rw [ramp_high h.1 hx, smooth_low h.2 h1]
  · rfl

theorem smooth_high {V : Nat → Rat} {x : Rat} : ∀ {p : Point} {l : List Point}, rising (p :: l) = true → (l.getLastD p).1 ≤ x → smooth V x (p :: l) = V (l.getLastD p).2
  | p, [], _, _ => rfl
  | p, q :: l, h, hx => by
    have h' := h
    unfold rising at h'; rw [Bool.and_eq_true, decide_eq_true_eq] at h'
    have e : (q :: l).getLastD p = l.getLastD q := by cases l <;> rfl
    rw [e] at hx ⊢
    have up : ∀ {q : Point} {l : List Point}, rising (q :: l) = true → q.1 ≤ (l.getLastD q).1 := by
      intro q l
      induction l generalizing q with
      | nil => intro _; exact Rat.le_refl
      | cons r l ih =>
        intro h; unfold rising at h; rw [Bool.and_eq_true, decide_eq_true_eq] at h
        have := ih h.2; rw [show (r :: l).getLastD q = l.getLastD r by cases l <;> rfl]; grind
    rw [smooth_skip h (Rat.le_trans (up h'.2) hx)]; exact smooth_high h'.2 hx

/-! ## Cubiomes -/

/-- the points are at the same places in both, all slopes are 0, and `R` is true for the numbers of the values -/
def Level (R : Nat → Kid → Prop) : List Point → List Knot → Prop
  | [], [] => True
  | a :: K, p :: l => a.1 = p.loc ∧ p.der = 0 ∧ R a.2 p.val ∧ Level R K l
  | _, _ => False

/-- the rounding between any two points is at most `r` -/
def flatFits (M D r : Rat) : List Point → Bool
  | p :: q :: l => betweenFits (q.1 - p.1) M D 0 0 && decide ((betweenEst (q.1 - p.1) M D 0 0).r.e ≤ r) && flatFits M D r (q :: l)
  | _ => true

theorem hermite_flat {p q : Knot} {f a b : Rat} (hp : p.der = 0) (hq : q.der = 0) : hermite p q f a b = a + ease ((f - p.loc) / (q.loc - p.loc)) * (b - a) := by
  unfold hermite ease; rw [hp, hq]; dsimp only; grind

variable {R : Nat → Kid → Prop} {V : Nat → Rat} {val : Kid → Can Rat} {e M D r f : Rat}

theorem between_flat (hv : ∀ c k, R c k → ∀ v, val k v → ab (v - V c) ≤ e) (hM : ∀ c k, R c k → ab (V c) + e ≤ M) (hD : ∀ c k c' k', R c k → R c' k' → ab (V c' - V c) + 2 * e ≤ D)
    {a b : Point} {p q : Knot} (ha : a.1 = p.loc ∧ p.der = 0 ∧ R a.2 p.val) (hb : b.1 = q.loc ∧ q.der = 0 ∧ R b.2 q.val) (hab : a.1 < b.1) (h0 : a.1 ≤ f) (h1 : f ≤ b.1)
    (hf : betweenFits (b.1 - a.1) M D 0 0 = true) (hr : (betweenEst (b.1 - a.1) M D 0 0).r.e ≤ r) {v : Rat} (h : (do let x ← val p.val; let y ← val q.val; between all p q f x y : Can Rat) v) :
    ab (v - ramp V a b f) ≤ e + r := by
  obtain ⟨x, hx, y, hy, h⟩ := h
  have ex := hv _ _ ha.2.2 x hx; have ey := hv _ _ hb.2.2 y hy
  have mx := hM _ _ ha.2.2; have my := hM _ _ hb.2.2; have d := hD _ _ _ _ ha.2.2 hb.2.2
  have p1 := ha.1; have q1 := hb.1
  have B := between_off (p := p) (q := q) (M := M) (D := D) (f := f) (by grind) (by grind)
    (show ab x ≤ M by have := ab_add (x - V a.2) (V a.2); rw [show x - V a.2 + V a.2 = x by grind] at this; grind)
    (show ab y ≤ M by have := ab_add (y - V b.2) (V b.2); rw [show y - V b.2 + V b.2 = y by grind] at this; grind)
    (by
      have := ab_add (y - V b.2 - (x - V a.2)) (V b.2 - V a.2); have := ab_sub (y - V b.2) (x - V a.2)
      rw [show y - V b.2 - (x - V a.2) + (V b.2 - V a.2) = y - x by grind] at *; grind)
    (by rw [ha.2.1, hb.2.1, ← ha.1, ← hb.1]; exact hf) h
  have B := B.off
  rw [ha.2.1, hb.2.1, ← ha.1, ← hb.1] at B
  have C := hermite_conv (p := p) (q := q) (f := f) (by grind) (by grind) (by grind) ex ey
  have E : hermite p q f (V a.2) (V b.2) = ramp V a b f := by
    rw [hermite_flat ha.2.1 hb.2.1]; unfold ramp
    rw [clamp_same (share_range h0 h1 hab), ha.1, hb.1]
  rw [E] at C
  have := ab_via v (hermite p q f x y) (ramp V a b f); grind

theorem last_loc : ∀ {K : List Point} {l : List Knot} {a : Point} {p : Knot}, Level R (a :: K) (p :: l) →
    (K.getLastD a).1 = (l.getLastD p).loc ∧ (l.getLastD p).der = 0 ∧ R (K.getLastD a).2 (l.getLastD p).val
  | [], [], _, _, h => ⟨h.1, h.2.1, h.2.2.1⟩
  | b :: K, q :: l, a, p, h => by
    rw [show (b :: K).getLastD a = K.getLastD b by cases K <;> rfl, show (q :: l).getLastD p = l.getLastD q by cases l <;> rfl]
    exact last_loc h.2.2.2
  | [], _ :: _, _, _, h => h.2.2.2.elim
  | _ :: _, [], _, _, h => h.2.2.2.elim

theorem seek_flat (hv : ∀ c k, R c k → ∀ v, val k v → ab (v - V c) ≤ e) (hM : ∀ c k, R c k → ab (V c) + e ≤ M) (hD : ∀ c k c' k', R c k → R c' k' → ab (V c' - V c) + 2 * e ≤ D) :
    ∀ {l : List Knot} {K : List Point} {a b : Point} {p q : Knot}, Level R (a :: b :: K) (p :: q :: l) → rising (a :: b :: K) = true → flatFits M D r (a :: b :: K) = true → a.1 ≤ f →
      f < (l.getLastD q).loc → ∀ v, seek all val f (p :: q :: l) v → ab (v - smooth V f (a :: b :: K)) ≤ e + r
  | l, K, a, b, p, q, hF, hr, hf, h0, h1, v, h => by
    have r1 := hr
    unfold rising at r1; rw [Bool.and_eq_true, decide_eq_true_eq] at r1
    have f1 := hf
    unfold flatFits at f1; rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at f1
    have hb := hF.2.2.2
    unfold seek at h
    split at h
    · rename_i c
      rw [smooth_skip hr (by rw [hb.1]; exact c.2)]
      cases l with
      | nil => exact absurd rfl c.1
      | cons s l =>
        cases K with
        | nil => exact hb.2.2.2.elim
        | cons d K => exact seek_flat hv hM hD hb r1.2 f1.2 (by rw [hb.1]; exact c.2) (by rwa [show (s :: l).getLastD q = l.getLastD s by cases l <;> rfl] at h1) v h
    · rename_i c
      have : f < b.1 := by
        rw [hb.1]
        by_cases e : l = []
        · subst e; exact h1
        · have : ¬ q.loc ≤ f := fun hh => c ⟨e, hh⟩
          grind
      rw [show smooth V f (a :: b :: K) = ramp V a b f by unfold smooth; exact ite_eq_left (Rat.le_of_lt this)]
      exact between_flat hv hM hD ⟨hF.1, hF.2.1, hF.2.2.1⟩ ⟨hb.1, hb.2.1, hb.2.2.1⟩ r1.1 h0 (Rat.le_of_lt this) f1.1.1 f1.1.2 h

/-- **The rounding in an outer spline**: `e` for the values at its points, and `r` in it -/
theorem tier_flat (hv : ∀ c k, R c k → ∀ v, val k v → ab (v - V c) ≤ e) (hM : ∀ c k, R c k → ab (V c) + e ≤ M) (hD : ∀ c k c' k', R c k → R c' k' → ab (V c' - V c) + 2 * e ≤ D)
    {K : List Point} {l : List Knot} (hF : Level R K l) (h0 : K ≠ []) (hr : rising K = true) (hf : flatFits M D r K = true) (r0 : 0 ≤ r) {v : Rat} (h : tier all val f l v) :
    ab (v - smooth V f K) ≤ e + r := by
  have out : ∀ {c : Point} {p : Knot}, p.der = 0 → R c.2 p.val → beyond all val f p v → ab (v - V c.2) ≤ e + r := by
    intro c p hp hc ⟨v', h1, h2⟩
    dsimp only at h2
    rw [ite_eq_left hp] at h2
    rw [show v = v' from h2]; have := hv _ _ hc v' h1; grind
  cases K with
  | nil => exact absurd rfl h0
  | cons a K =>
    cases l with
    | nil => exact hF.elim
    | cons p l =>
      have L := last_loc hF
      unfold tier at h
      dsimp only at h
      split at h
      · rename_i c
        split at h
        · rename_i c1
          rw [smooth_low hr (by rw [hF.1]; exact c1)]; exact out hF.2.1 hF.2.2.1 h
        · rename_i c1
          have c2 := c.resolve_left c1
          rw [smooth_high hr (by rw [L.1]; exact c2)]; exact out L.2.1 L.2.2 h
      · rename_i c
        have c1 : ¬ f ≤ p.loc := fun h => c (Or.inl h)
        have c2 : ¬ (l.getLastD p).loc ≤ f := fun h => c (Or.inr h)
        cases l with
        | nil => exact absurd (show p.loc ≤ f by grind) c2
        | cons q l =>
          cases K with
          | nil => exact hF.2.2.2.elim
          | cons b K => exact seek_flat hv hM hD hF hr hf (by rw [hF.1]; grind) (by rw [show (q :: l).getLastD p = l.getLastD q by cases l <;> rfl] at c2; grind) v h

/-! ## How much a spline changes -/

theorem ramp_mix (p q : Point) (x : Rat) : ∃ S, 0 ≤ S ∧ S ≤ 1 ∧ ∀ V : Nat → Rat, ramp V p q x = (1 - S) * V p.2 + S * V q.2 :=
  ⟨ease (clamp ((x - p.1) / (q.1 - p.1))), (ease_range (clamp_range _)).1, (ease_range (clamp_range _)).2, fun V => by unfold ramp; grind⟩

/-- not more than the values at its points -/
theorem smooth_conv {V V' : Nat → Rat} {x e : Rat} : ∀ {K : List Point}, K ≠ [] → (∀ p ∈ K, ab (V' p.2 - V p.2) ≤ e) → ab (smooth V' x K - smooth V x K) ≤ e
  | [], h, _ => absurd rfl h
  | [p], _, h => h p List.mem_cons_self
  | p :: q :: l, _, h => by
    unfold smooth
    split
    · obtain ⟨S, s0, s1, hS⟩ := ramp_mix p q x
      rw [hS, hS]
      have := ab_mix_le s0 s1 (h p List.mem_cons_self) (h q (List.mem_cons_of_mem _ List.mem_cons_self))
      rwa [show (1 - S) * V' p.2 + S * V' q.2 - ((1 - S) * V p.2 + S * V q.2) = (1 - S) * (V' p.2 - V p.2) + S * (V' q.2 - V q.2) by grind]
    · exact smooth_conv (by simp) fun r hr => h r (List.mem_cons_of_mem _ hr)

theorem smooth_range {V : Nat → Rat} {x lo hi : Rat} : ∀ {K : List Point}, K ≠ [] → (∀ p ∈ K, lo ≤ V p.2 ∧ V p.2 ≤ hi) → lo ≤ smooth V x K ∧ smooth V x K ≤ hi
  | [], h, _ => absurd rfl h
  | [p], _, h => h p List.mem_cons_self
  | p :: q :: l, _, h => by
    unfold smooth
    split
    · obtain ⟨S, s0, s1, hS⟩ := ramp_mix p q x
      have a := h p List.mem_cons_self; have b := h q (List.mem_cons_of_mem _ List.mem_cons_self)
      have := mix_le s0 s1 a.2 b.2; have := mix_le s0 s1 (show -V p.2 ≤ -lo by grind) (show -V q.2 ≤ -lo by grind)
      rw [hS]; constructor <;> grind
    · exact smooth_range (by simp) fun r hr => h r (List.mem_cons_of_mem _ hr)

/-- the most that the values at two points can differ, when `g` has their ranges -/
def apart (g : Nat → Rat × Rat) (p q : Point) : Rat := max ((g p.2).2 - (g q.2).1) ((g q.2).2 - (g p.2).1)
/-- `L` is enough for every part, for the distance as a part of the number it is at (`o` is for those near 0) -/
def steepOk (g : Nat → Rat × Rat) (o L : Rat) : List Point → Bool
  | p :: q :: l => (p.2 == q.2 || decide (0 ≤ apart g p q ∧ 3 / 2 * apart g p q * (max (ab p.1) (ab q.1) + o) ≤ L * (q.1 - p.1))) && steepOk g o L (q :: l)
  | _ => true

theorem ramp_move {V : Nat → Rat} {g : Nat → Rat × Rat} {o L w x y : Rat} {p q : Point} (hpq : p.1 < q.1) (hp : (g p.2).1 ≤ V p.2 ∧ V p.2 ≤ (g p.2).2)
    (hq : (g q.2).1 ≤ V q.2 ∧ V q.2 ≤ (g q.2).2) (hs : (p.2 == q.2 || decide (0 ≤ apart g p q ∧ 3 / 2 * apart g p q * (max (ab p.1) (ab q.1) + o) ≤ L * (q.1 - p.1))) = true)
    (hL : 0 ≤ L) (hxy : x ≤ y) (hy : y ≤ q.1) (w0 : 0 ≤ w) (hw : w ≤ ab y + o) : ab (ramp V p q y - ramp V p q x) * w ≤ L * (y - x) := by
  have L0 := Rat.mul_nonneg hL (show 0 ≤ y - x by grind)
  have zero : ramp V p q y = ramp V p q x → ab (ramp V p q y - ramp V p q x) * w ≤ L * (y - x) := fun e => by rw [e, show ∀ a : Rat, a - a = 0 from fun a => by grind, ab_zero]; grind
  rw [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hs
  rcases hs with e | ⟨h0, h⟩
  · exact zero (by unfold ramp; rw [e]; grind)
  by_cases c : y ≤ p.1
  · exact zero (by rw [ramp_low hpq c, ramp_low hpq (Rat.le_trans hxy c)])
  -- instead of x the first point, if x is before it
  let x' := if x ≤ p.1 then p.1 else x
  have ex : ramp V p q x = ramp V p q x' := by
    show _ = ramp V p q (if x ≤ p.1 then p.1 else x)
    split
    · rename_i h; rw [ramp_low hpq h, ramp_low hpq Rat.le_refl]
    · rfl
  have x1 : x ≤ x' ∧ p.1 ≤ x' ∧ x' ≤ y := by show x ≤ (if x ≤ p.1 then p.1 else x) ∧ p.1 ≤ (if x ≤ p.1 then p.1 else x) ∧ (if x ≤ p.1 then p.1 else x) ≤ y; split <;> refine ⟨?_, ?_, ?_⟩ <;> grind
  rw [ex]
  generalize x' = z at *
  have W : 0 < q.1 - p.1 := by grind
  have r1 := share_range x1.2.1 (Rat.le_trans x1.2.2 hy) hpq; have r2 := share_range (Rat.le_trans x1.2.1 x1.2.2) hy hpq
  have d1 : (z - p.1) / (q.1 - p.1) * (q.1 - p.1) = z - p.1 := Rat.div_mul_cancel (by grind)
  have d2 : (y - p.1) / (q.1 - p.1) * (q.1 - p.1) = y - p.1 := Rat.div_mul_cancel (by grind)
  unfold ramp
  rw [clamp_same r1, clamp_same r2]
  generalize (z - p.1) / (q.1 - p.1) = j at *; generalize (y - p.1) / (q.1 - p.1) = k at *
  have jk : j ≤ k := Rat.le_of_mul_le_mul_right (by rw [d1, d2]; grind) W
  have E := ease_up r1.1 jk r2.2
  have D : ab (V q.2 - V p.2) ≤ apart g p q := by
    have := le_max1 ((g p.2).2 - (g q.2).1) ((g q.2).2 - (g p.2).1); have := le_max2 ((g p.2).2 - (g q.2).1) ((g q.2).2 - (g p.2).1)
    unfold apart; rw [ab_le]; constructor <;> grind
  have my : ab y ≤ max (ab p.1) (ab q.1) := by
    have := ends_most (c := 0) (show p.1 ≤ y by grind) hy
    rwa [show ∀ a : Rat, a - 0 = a from fun a => by grind, show ∀ a : Rat, a - 0 = a from fun a => by grind, show ∀ a : Rat, a - 0 = a from fun a => by grind] at this
  generalize apart g p q = G at *; generalize max (ab p.1) (ab q.1) = N at *
  have e1 : ab (V p.2 + ease k * (V q.2 - V p.2) - (V p.2 + ease j * (V q.2 - V p.2))) ≤ 3 / 2 * (k - j) * G := by
    rw [show V p.2 + ease k * (V q.2 - V p.2) - (V p.2 + ease j * (V q.2 - V p.2)) = (ease k - ease j) * (V q.2 - V p.2) by grind]
    exact ab_mul_le (by rw [ab_of_nonneg E.1]; exact E.2) D
  refine Rat.le_of_mul_le_mul_right (c := q.1 - p.1) ?_ W
  have kj : (k - j) * (q.1 - p.1) = y - z := by grind
  have s1 := Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_right e1 w0) (Rat.le_of_lt W)
  have s2 : 3 / 2 * (k - j) * G * w * (q.1 - p.1) = (y - z) * (3 / 2 * G * w) := by rw [← kj]; grind
  have s3 := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (show w ≤ N + o by grind) (show 0 ≤ 3 / 2 * G by grind)) h) (show 0 ≤ y - z by grind)
  have s4 := Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_left (show y - z ≤ y - x by grind) hL) (Rat.le_of_lt W)
  grind

/-- **How much an outer spline changes** between `x` and `y`, if `w` is at most as far from 0 as any number between those -/
theorem smooth_move {V : Nat → Rat} {g : Nat → Rat × Rat} {o L w : Rat} (hL : 0 ≤ L) (w0 : 0 ≤ w) : ∀ {K : List Point}, rising K = true → steepOk g o L K = true →
    (∀ p ∈ K, (g p.2).1 ≤ V p.2 ∧ V p.2 ≤ (g p.2).2) → ∀ {x y : Rat}, x ≤ y → (∀ z, x ≤ z → z ≤ y → w ≤ ab z + o) → ab (smooth V y K - smooth V x K) * w ≤ L * (y - x)
  | [], _, _, _, x, y, h, _ | [_], _, _, _, x, y, h, _ => by
    have := Rat.mul_nonneg hL (show 0 ≤ y - x by grind)
    unfold smooth; rw [show ∀ a : Rat, a - a = 0 from fun a => by grind, ab_zero]; grind
  | p :: q :: l, hr, hs, hg, x, y, hxy, hw => by
    have r1 := hr
    unfold rising at r1; rw [Bool.and_eq_true, decide_eq_true_eq] at r1
    unfold steepOk at hs; rw [Bool.and_eq_true] at hs
    have hp := hg p List.mem_cons_self; have hq := hg q (List.mem_cons_of_mem _ List.mem_cons_self)
    have IH := fun {x y} => smooth_move hL w0 r1.2 hs.2 (fun p h => hg p (List.mem_cons_of_mem _ h)) (x := x) (y := y)
    have first : ∀ {x}, x ≤ q.1 → smooth V x (p :: q :: l) = ramp V p q x := fun h => by unfold smooth; exact ite_eq_left h
    by_cases c : y ≤ q.1
    · rw [first c, first (Rat.le_trans hxy c)]
      exact ramp_move r1.1 hp hq hs.1 hL hxy c w0 (hw y hxy Rat.le_refl)
    by_cases d : q.1 ≤ x
    · rw [smooth_skip hr d, smooth_skip hr (Rat.le_trans d hxy)]; exact IH hxy hw
    · have a := ramp_move r1.1 hp hq hs.1 hL (show x ≤ q.1 by grind) Rat.le_refl w0 (hw q.1 (by grind) (by grind))
      have b := IH (show q.1 ≤ y by grind) fun z h1 h2 => hw z (by grind) h2
      rw [← first Rat.le_refl, ← first (show x ≤ q.1 by grind)] at a
      rw [← smooth_skip hr Rat.le_refl, ← smooth_skip hr (show q.1 ≤ y by grind)] at b
      have := Rat.mul_le_mul_of_nonneg_right (ab_via (smooth V y (p :: q :: l)) (smooth V q.1 (p :: q :: l)) (smooth V x (p :: q :: l))) w0
      grind

end MeasureProof
