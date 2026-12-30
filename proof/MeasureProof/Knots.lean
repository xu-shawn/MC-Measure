import MeasureProof.Levels

/-! # `knots_range` in tile.c

It finds the range of an outer spline from the range of `x` and the ranges of the values at its points. -/

namespace MeasureProof

def knot (K : List Point) (i : Nat) : Point := K.getD i (0, 0)
/-- the two points of part `i`: `l` and `r` -/
def leftOf (i : Nat) : Nat := if i = 0 then 0 else i - 1
def rightOf (K : List Point) (i : Nat) : Nat := if i < K.length then i else i - 1
/-- the parts are between the points, before the first and after the last -/
def spotOf (K : List Point) (x : Rat) : Nat := below (K.map (·.1)) x

section
variable {m : Type → Type} [Monad m] (A : Arith m)

/-- `k * k * (3.0f - 2.0f * k)` -/
def easeIn (k : Rat) : m Rat := do A.mul (← A.mul k k) (← A.sub 3 (← A.mul 2 k))

/-- `v` for part `i` -/
def knotRange (K : List Point) (x : Span) (child : Nat → m Span) (i : Nat) : m Span := do
  let l := knot K (leftOf i)
  let r := knot K (rightOf K i)
  let a ← child l.2
  if r.2 = l.2 then return a else
    let b ← child r.2
    let q ← A.div 1 (← A.sub r.1 l.1)
    let k0 ← A.mul (← A.sub x.lo l.1) q
    let k1 ← A.mul (← A.sub x.hi l.1) q
    let s0 ← easeIn A (vmax k0 0)
    let s1 ← easeIn A (vmin k1 1)
    let l0 ← A.sub b.lo a.lo
    let h0 ← A.sub b.hi a.hi
    let lo ← A.add a.lo (vmin (← A.mul s0 l0) (← A.mul s1 l0))
    let hi ← A.add a.hi (vmax (← A.mul s0 h0) (← A.mul s1 h0))
    return ⟨lo, hi⟩

/-- `in`: is some of the range in that part -/
def inPart (K : List Point) (x : Span) (i : Nat) : Prop := (i = 0 ∨ (knot K (leftOf i)).1 ≤ x.hi) ∧ (K.length ≤ i ∨ x.lo ≤ (knot K (rightOf K i)).1)
instance (K : List Point) (x : Span) (i : Nat) : Decidable (inPart K x i) := by unfold inPart; infer_instance

/-- the loop, from part `i` to `i + n` -/
def knotLoop (K : List Point) (x : Span) (child : Nat → m Span) (i : Nat) : Nat → m Span
  | 0 => do
    let v ← knotRange A K x child i
    return if inPart K x i then v else ⟨100000000, -100000000⟩
  | n + 1 => do
    let y ← knotLoop K x child i n
    let v ← knotRange A K x child (i + n + 1)
    return if inPart K x (i + n + 1) then ⟨vmin y.lo v.lo, vmax y.hi v.hi⟩ else y

/-- `knots_range`, where the lowest and highest `x` of all lanes are `x0` and `x1` -/
def knotsRange (K : List Point) (x : Span) (x0 x1 : Rat) (child : Nat → m Span) : m Span :=
  let i := spotOf K x0; let j := spotOf K x1
  if i = j then knotRange A K x child i else knotLoop A K x child i (j - i)
end

/-! ## Without rounding -/

/-- the spline in part `i` -/
def spotX (V : Nat → Rat) (K : List Point) (i : Nat) (x : Rat) : Rat :=
  if (knot K (rightOf K i)).2 = (knot K (leftOf i)).2 then V (knot K (leftOf i)).2 else ramp V (knot K (leftOf i)) (knot K (rightOf K i)) x

theorem spotX_same {V : Nat → Rat} {K : List Point} {i : Nat} {x : Rat} (h : rightOf K i = leftOf i) : spotX V K i x = V (knot K (leftOf i)).2 := ite_eq_left (by rw [h])

theorem spotOf_cons {p : Point} {K : List Point} {x : Rat} : spotOf (p :: K) x = if p.1 < x then spotOf K x + 1 else 0 := by
  unfold spotOf below; rw [List.map_cons, List.takeWhile_cons]; by_cases h : p.1 < x <;> simp [h]

theorem smooth_part {V : Nat → Rat} {x : Rat} : ∀ {K : List Point}, K ≠ [] → rising K = true → smooth V x K = spotX V K (spotOf K x) x
  | [], h, _ => absurd rfl h
  | [p], _, _ => by
    rw [spotOf_cons, show spotOf [] x = 0 from rfl]
    split <;> rw [spotX_same rfl] <;> rfl
  | p :: q :: l, _, h => by
    have r1 := h
    unfold rising at r1; rw [Bool.and_eq_true, decide_eq_true_eq] at r1
    by_cases c : p.1 < x
    · by_cases d : q.1 < x
      · rw [smooth_skip h (Rat.le_of_lt d), smooth_part (by simp) r1.2, spotOf_cons (p := p), ite_eq_left c, spotOf_cons (p := q), ite_eq_left d]
        have e1 : leftOf (spotOf l x + 1 + 1) = leftOf (spotOf l x + 1) + 1 := by unfold leftOf; simp
        have e2 : rightOf (p :: q :: l) (spotOf l x + 1 + 1) = rightOf (q :: l) (spotOf l x + 1) + 1 := by
          unfold rightOf; rw [List.length_cons (a := p)]; by_cases h : spotOf l x + 1 < (q :: l).length
          · rw [ite_eq_left h, ite_eq_left (by omega)]
          · rw [ite_eq_right h, ite_eq_right (by omega)]; omega
        unfold spotX; rw [e1, e2]; rfl
      · rw [spotOf_cons, ite_eq_left c, spotOf_cons, ite_eq_right d]
        have e1 : leftOf (0 + 1) = 0 := rfl
        have e2 : rightOf (p :: q :: l) (0 + 1) = 1 := by unfold rightOf; simp
        unfold spotX; rw [e1, e2]
        have e3 : smooth V x (p :: q :: l) = ramp V p q x := by unfold smooth; exact ite_eq_left (by grind)
        have e4 : knot (p :: q :: l) 0 = p := rfl
        have e5 : knot (p :: q :: l) 1 = q := rfl
        rw [e3, e4, e5]
        split
        · rename_i e; unfold ramp; rw [e]; grind
        · rfl
    · rw [spotOf_cons, ite_eq_right c, smooth_low h (by grind)]
      have e2 : rightOf (p :: q :: l) 0 = 0 := by unfold rightOf; simp
      rw [spotX_same e2]; rfl

/-! ## Rounding in one part -/

/-- `(z) * q` where `q` is `1 / w`: how far it is from `z / w` -/
theorem share_off {w z W q y k : Rat} (h0 : 1 / 128 ≤ w) (h1 : w ≤ 4) (hz : ab z ≤ 200000) (hW : Rounds w W) (hq : Rounds (1 / W) q) (hy : Rounds z y) (hk : k = y * q ∨ Rounds (y * q) k) :
    ab (k - z / w) ≤ 401 / 100 * u * ab (z / w) + u / 8000 := by
  have w0 : 0 < w := by grind
  have a := hW.part (by rw [ab_of_nonneg (by grind)]; grind)
  rw [ab_of_nonneg (Rat.le_of_lt w0)] at a
  have a' := ab_le.1 a
  have W0 : 1 / 129 ≤ W := by unfold u speck at a'; grind
  have W1 : W ≤ 5 := by unfold u speck at a'; grind
  have cW : 1 / W * W = 1 := Rat.div_mul_cancel (by grind)
  have p1 : 0 ≤ 1 / W := by rw [Rat.div_def]; exact Rat.mul_nonneg (by decide) (Rat.le_of_lt (Rat.inv_pos.2 (by grind)))
  have p2 : 1 / W ≤ 129 := Rat.le_of_mul_le_mul_right (c := W) (by rw [cW]; grind) (by grind)
  have b := hq.part (by rw [ab_of_nonneg p1]; grind)
  rw [ab_of_nonneg p1] at b
  have q1 : ab q ≤ 130 := by have := ab_add (q - 1 / W) (1 / W); rw [ab_of_nonneg p1, show q - 1 / W + 1 / W = q by grind] at this; unfold u speck at b; grind
  -- q times w is nearly 1
  have c1 : ab (q * W - 1) ≤ 10001 / 10000 * u := by
    have := ab_mul_le b (show ab W ≤ W by rw [ab_of_nonneg (by grind)]; exact Rat.le_refl)
    rw [show (q - 1 / W) * W = q * W - 1 by grind, Rat.add_mul, Rat.mul_assoc, cW] at this
    have := Rat.mul_le_mul_of_nonneg_left W1 (show (0 : Rat) ≤ speck by decide +kernel); unfold u speck at *; grind
  have c2 : ab (q * (W - w)) ≤ ab (q * w) * (10001 / 10000 * u) := by
    have s1 : u * w + speck ≤ w * (10001 / 10000 * u) := by unfold u speck; grind
    have := ab_mul_le (show ab q ≤ ab q from Rat.le_refl) (Rat.le_trans a s1)
    rw [ab_mul q w, ab_of_nonneg (Rat.le_of_lt w0)]; grind
  have c3 : ab (q * w - 1) ≤ 2001 / 1000 * u := by
    have h1 := ab_sub (q * W - 1) (q * (W - w)); rw [show q * W - 1 - q * (W - w) = q * w - 1 by grind] at h1
    have h2 := ab_add (q * w - 1) 1; rw [show q * w - 1 + 1 = q * w by grind, show ab (1 : Rat) = 1 by decide] at h2
    have h3 := Rat.mul_le_mul_of_nonneg_right h2 (show 0 ≤ 10001 / 10000 * u by decide +kernel)
    generalize ab (q * w - 1) = A at *; generalize ab (q * w) = B at *; unfold u at *; grind
  have cz : z / w * w = z := Rat.div_mul_cancel (by grind)
  have d := hy.part (by grind)
  have zw : ab z = ab (z / w) * w := by have := ab_mul (z / w) w; rwa [cz, ab_of_nonneg (Rat.le_of_lt w0)] at this
  have T1 : ab (z / w) ≤ 25600000 := Rat.le_of_mul_le_mul_right (c := w) (by rw [← zw]; grind) w0
  generalize hT : z / w = T at *
  have T0 := ab_nonneg T
  have e1 : ab ((y - z) * q) ≤ u * ab T * ab (q * w) + speck * 130 := by
    have h1 := ab_mul_le d (show ab q ≤ ab q from Rat.le_refl)
    rw [zw, Rat.add_mul] at h1
    have h2 := Rat.mul_le_mul_of_nonneg_left q1 (show (0 : Rat) ≤ speck by decide +kernel)
    rw [ab_mul q w, ab_of_nonneg (Rat.le_of_lt w0)]; grind
  have e2 : ab (T * (q * w - 1)) ≤ ab T * (2001 / 1000 * u) := ab_mul_le Rat.le_refl c3
  have q2 : ab (q * w) ≤ 1001 / 1000 := by
    have h2 := ab_add (q * w - 1) 1; rw [show q * w - 1 + 1 = q * w by grind, show ab (1 : Rat) = 1 by decide] at h2; unfold u at c3; grind
  have e3 := Rat.mul_le_mul_of_nonneg_left q2 (Rat.mul_nonneg (Rat.le_of_lt u_pos) T0)
  have e4 : ab (y * q - T) ≤ 3003 / 1000 * u * ab T + speck * 130 := by
    have := ab_add ((y - z) * q) (T * (q * w - 1)); rw [show (y - z) * q + T * (q * w - 1) = y * q - T by rw [← cz]; grind] at this; have := Rat.mul_nonneg (Rat.le_of_lt u_pos) T0; grind
  have e5 : ab (y * q) ≤ 1001 / 1000 * ab T + 1 / 100000 := by
    have := ab_add (y * q - T) T; rw [show y * q - T + T = y * q by grind] at this
    have := Rat.mul_le_mul_of_nonneg_right (show 3003 / 1000 * u ≤ 1 / 1000 by decide +kernel) T0; unfold speck at e4; grind
  have e6 := near_of_exact hk (by grind)
  have e7 := Rat.mul_le_mul_of_nonneg_left e5 (Rat.le_of_lt u_pos)
  have e8 := ab_via k (y * q) T
  clear hy hk hq hW a b c1 c2 c3 cz d zw e1 e2 e3 e5 T1 q1 q2 W0 W1 cW p1 p2 h0 h1 hz hT w0 a'
  unfold u speck at *; grind

/-- the calculation of `S` -/
def easeEst : Est :=
  let a := (Est.just (1003 / 1000)).round
  let b := (((Est.just (3003 / 1000)).plus (Est.just (1001 / 500)).round).tight (3003 / 1000)).round
  ((a.mul b).tight 1).round

theorem easeIn_off {k s : Rat} (h0 : -1 / 1000 ≤ k) (h1 : k ≤ 1001 / 1000) (hs : easeIn all k s) : (Est.mk 1 (10 * u)).Of s (ease k) := by
  obtain ⟨a, ha, b, hb, c, hc, hs⟩ := hs
  have ak : ab k ≤ 1001 / 1000 := by rw [ab_le]; constructor <;> grind
  have er : 0 ≤ ease k ∧ ease k ≤ 1 := by
    refine ⟨Rat.mul_nonneg (sq_nonneg k) (by grind), ?_⟩
    have := Rat.mul_nonneg (sq_nonneg (1 - k)) (show 0 ≤ 1 + 2 * k by grind); unfold ease; grind
  have A := (Est.Of.just (show ab (k * k) ≤ 1003 / 1000 from Rat.le_trans (ab_mul_le ak ak) (by decide +kernel))).wide ha (by decide +kernel)
  have B := (Est.Of.just (show ab (2 * k) ≤ 1001 / 500 by rw [ab_mul, show ab (2 : Rat) = 2 by decide]; grind)).wide hb (by decide +kernel)
  have C := (((Est.Of.just (show ab (3 : Rat) ≤ 3003 / 1000 by decide +kernel)).minus B).tight (m := 3003 / 1000) (by rw [ab_le]; constructor <;> grind)).wide (Or.inr hc) (by decide +kernel)
  have E := ((A.mul C).tight (m := 1) (by show ab (ease k) ≤ 1; rw [ab_of_nonneg er.1]; exact er.2)).wide hs (by decide +kernel)
  exact ⟨by rw [ab_of_nonneg er.1]; exact er.2, Rat.le_trans E.off (by decide +kernel)⟩

/-- the part of `S` at an end of the range compared with the one at a number `x` in it -/
theorem ease_ends {k0 k1 j t : Rat} (hj : 0 ≤ j ∧ j ≤ 1) (h0 : k0 ≤ j + t) (h1 : j - t ≤ k1) (t0 : 0 ≤ t) :
    ease (vmax k0 0) ≤ ease j + 3 / 2 * t ∧ ease j - 3 / 2 * t ≤ ease (vmin k1 1) := by
  have low : ∀ {a b : Rat}, 0 ≤ a → a ≤ b + t → 0 ≤ b → b ≤ 1 → ease a ≤ ease b + 3 / 2 * t := by
    intro a b a0 h b0 b1
    by_cases c : a ≤ b
    · have := ease_up a0 c b1; grind
    by_cases d : a ≤ 1
    · have := ease_up b0 (show b ≤ a by grind) d; grind
    · have := ease_up b0 b1 Rat.le_refl
      have : ease a ≤ 1 := by have := Rat.mul_nonneg (sq_nonneg (1 - a)) (show 0 ≤ 1 + 2 * a by grind); unfold ease; grind
      have : ease 1 = 1 := by decide +kernel
      grind
  constructor
  · exact low (vmax_2 _ _) (by unfold vmax; split <;> grind) hj.1 hj.2
  · have a := vmin_2 k1 1
    have b : j - t ≤ vmin k1 1 := by unfold vmin; split <;> grind
    generalize vmin k1 1 = k at *
    by_cases c : 0 ≤ k
    · have := low (a := j) (b := k) hj.1 (by grind) c a; grind
    · have := ease_up (Rat.le_refl) hj.1 hj.2
      have e0 : ease 0 = 0 := by decide +kernel
      have : 0 ≤ ease k := Rat.mul_nonneg (sq_nonneg k) (by grind)
      grind

theorem ends_mix {S0 S1 S L D t : Rat} (h0 : S0 ≤ S + t) (h1 : S - t ≤ S1) (hL : ab L ≤ D) (t0 : 0 ≤ t) :
    vmin (S0 * L) (S1 * L) ≤ S * L + t * D ∧ S * L - t * D ≤ vmax (S0 * L) (S1 * L) := by
  have L1 := ab_le.1 hL
  have tL := Rat.mul_le_mul_of_nonneg_left L1.1 t0; have tL' := Rat.mul_le_mul_of_nonneg_left L1.2 t0
  have a := vmin_1 (S0 * L) (S1 * L); have b := vmin_2 (S0 * L) (S1 * L); have c := vmax_1 (S0 * L) (S1 * L); have d := vmax_2 (S0 * L) (S1 * L)
  rcases Rat.le_total (a := 0) (b := L) with h | h
  · have := Rat.mul_le_mul_of_nonneg_right h0 h; have := Rat.mul_le_mul_of_nonneg_right h1 h; constructor <;> grind
  · have := Rat.mul_le_mul_of_nonneg_right h0 (show 0 ≤ -L by grind); have := Rat.mul_le_mul_of_nonneg_right h1 (show 0 ≤ -L by grind); constructor <;> grind

/-- `y.lo..y.hi` has `v` in it, but for `e` -/
def Span.near (y : Span) (e v : Rat) : Prop := y.lo - e ≤ v ∧ v ≤ y.hi + e

/-- the bound for the rounding in `knots_range` -/
def knotErr : Rat := 151 * u

theorem vmin_near {a b c d e : Rat} (h : ab (a - c) ≤ e) (k : ab (b - d) ≤ e) : ab (vmin a b - vmin c d) ≤ e := by
  rw [ab_le] at *; unfold vmin; split <;> split <;> constructor <;> grind
theorem vmax_near {a b c d e : Rat} (h : ab (a - c) ≤ e) (k : ab (b - d) ≤ e) : ab (vmax a b - vmax c d) ≤ e := by
  rw [ab_le] at *; unfold vmax; split <;> split <;> constructor <;> grind
theorem vmin_pick (a b : Rat) : vmin a b = a ∨ vmin a b = b := by unfold vmin; split <;> simp
theorem vmax_pick (a b : Rat) : vmax a b = a ∨ vmax a b = b := by unfold vmax; split <;> simp

/-- one end of `v`: `a + S (b - a)` for `S0` or `S1`, that are calculated as `s0` and `s1` -/
theorem end_off {a b l S0 S1 s0 s1 m0 m1 : Rat} {pick : Rat → Rat → Rat} (hp : ∀ a b, pick a b = a ∨ pick a b = b) (hn : ∀ a b c d e, ab (a - c) ≤ e → ab (b - d) ≤ e → ab (pick a b - pick c d) ≤ e)
    {M : Rat} (hM : 0 ≤ M ∧ M ≤ 4001 / 1000) (ha : ab a ≤ M) (hb : ab b ≤ M) (hl : Rounds (b - a) l) (h0 : (Est.mk 1 (10 * u)).Of s0 S0) (h1 : (Est.mk 1 (10 * u)).Of s1 S1)
    (p0 : 0 ≤ S0) (p1 : 0 ≤ S1) (hm0 : m0 = s0 * l ∨ Rounds (s0 * l) m0) (hm1 : m1 = s1 * l ∨ Rounds (s1 * l) m1) {r : Rat} (hr : Rounds (a + pick m0 m1) r) :
    ab (r - (a + pick (S0 * (b - a)) (S1 * (b - a)))) ≤ 102 * u ∧ ab r ≤ M + 102 * u := by
  have L := (Est.Of.just (show ab (b - a) ≤ 8002 / 1000 by have := ab_sub b a; grind)).wide (Or.inr hl) (by decide +kernel)
  have e0 := Rat.le_trans ((h0.mul L).wide hm0 (by decide +kernel)).off (show _ ≤ 97 * u by decide +kernel)
  have e1 := Rat.le_trans ((h1.mul L).wide hm1 (by decide +kernel)).off (show _ ≤ 97 * u by decide +kernel)
  have near := hn _ _ _ _ _ e0 e1
  have most : ab (a + pick (S0 * (b - a)) (S1 * (b - a))) ≤ M := by
    rcases hp (S0 * (b - a)) (S1 * (b - a)) with e | e <;> rw [e]
    · have := ab_mix_le p0 (Rat.le_trans (le_ab _) h0.most) ha hb; rwa [show (1 - S0) * a + S0 * b = a + S0 * (b - a) by grind] at this
    · have := ab_mix_le p1 (Rat.le_trans (le_ab _) h1.most) ha hb; rwa [show (1 - S1) * a + S1 * b = a + S1 * (b - a) by grind] at this
  generalize pick (S0 * (b - a)) (S1 * (b - a)) = P at *; generalize pick m0 m1 = Q at *
  clear e0 e1 L hm0 hm1 h0 h1 hl hn hp
  have c := ab_add (a + P) (Q - P); rw [show a + P + (Q - P) = a + Q by grind] at c
  have d := hr.part (by unfold u at *; grind)
  have := ab_via r (a + Q) (a + P); rw [show a + Q - (a + P) = Q - P by grind] at this
  have := ab_add (r - (a + P)) (a + P); rw [show r - (a + P) + (a + P) = r by grind] at this
  unfold u speck at *; constructor <;> grind

section
variable {K : List Point} {x v : Span} {child : Nat → Can Span} {i : Nat} {N : Nat → Prop} {M : Rat}

/-- what is checked for a part: its points are not too close and not far from 0 -/
def partFits (K : List Point) (i : Nat) : Bool :=
  let l := knot K (leftOf i); let r := knot K (rightOf K i)
  r.2 == l.2 || decide (1 / 128 ≤ r.1 - l.1 ∧ r.1 - l.1 ≤ 4 ∧ ab l.1 ≤ 4)

theorem edge_low {T t k : Rat} (hT : T ≤ t) (h0 : 0 ≤ t) (h1 : t ≤ 1) (h : ab (k - T) ≤ 401 / 100 * u * ab T + u / 8000) : k ≤ t + 402 / 100 * u := by
  have h := ab_le.1 h
  rcases Rat.le_total (a := 0) (b := T) with c | c
  · rw [ab_of_nonneg c] at h; unfold u at *; grind
  · rw [ab_of_nonpos c] at h; unfold u at *; grind
theorem edge_high {T t k : Rat} (hT : t ≤ T) (h0 : 0 ≤ t) (h : ab (k - T) ≤ 401 / 100 * u * ab T + u / 8000) (h1 : t ≤ 1) : t - 402 / 100 * u ≤ k := by
  have h := ab_le.1 h
  rw [ab_of_nonneg (by grind)] at h; unfold u at *; grind

/-- **The range in one part.** No number in it is much over 4, and if `X` is in this part then the spline at `X` is in the range -/
theorem knotRange_off (hM : 0 ≤ M ∧ M ≤ 4001 / 1000) (hN : N (knot K (leftOf i)).2 ∧ N (knot K (rightOf K i)).2) (hf : partFits K i = true) (hx : x.In 100000) (hin : inPart K x i) (hi : i ≠ 0 ∧ i < K.length ∨ (knot K (rightOf K i)).2 = (knot K (leftOf i)).2)
    (hc : ∀ c, N c → ∀ y, child c y → y.In M) (h : knotRange all K x child i v) :
    v.In (M + 102 * u) ∧ ∀ (V : Nat → Rat) (e X : Rat), 0 ≤ e → (∀ c, N c → ∀ y, child c y → y.near e (V c)) → x.has X →
      (knot K (rightOf K i)).2 = (knot K (leftOf i)).2 ∨ ((knot K (leftOf i)).1 ≤ X ∧ X ≤ (knot K (rightOf K i)).1) → v.near (e + knotErr) (spotX V K i X) := by
  unfold knotRange at h
  unfold partFits at hf
  dsimp only at hf
  unfold spotX inPart at *
  generalize knot K (leftOf i) = l at *; generalize knot K (rightOf K i) = r at *
  obtain ⟨a, ha, h⟩ := h
  have k0 : 0 ≤ knotErr := by decide +kernel
  split at h
  · rename_i e
    rw [show v = a from h]
    have A := hc _ hN.1 _ ha
    have : 0 ≤ 102 * u := by decide +kernel
    refine ⟨⟨Rat.le_trans A.1 (by grind), Rat.le_trans A.2 (by grind)⟩, fun V e' X e0 hV _ _ => ?_⟩
    rw [ite_eq_left e]
    have := hV _ hN.1 _ ha; unfold Span.near at *; constructor <;> grind
  · rename_i ne
    obtain ⟨b, hb, W, hW, q, hq, y0, hy0, k0', hk0, y1, hy1, k1', hk1, s0, hs0, s1, hs1, l0, hl0, h0, hh0, m0, hm0, m1, hm1, lo, hlo, n0, hn0, n1, hn1, hi', hhi, hv⟩ := h
    rw [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hf
    obtain ⟨w0, w1, l4⟩ := hf.resolve_left ne
    have hi := hi.resolve_right ne
    have A := hc _ hN.1 _ ha; have B := hc _ hN.2 _ hb
    have r0 := hin.1.resolve_left hi.1; have r1 := hin.2.resolve_left (by omega)
    have W0 : 0 < r.1 - l.1 := by grind
    have off0 := share_off w0 w1 (show ab (x.lo - l.1) ≤ 200000 by have := ab_sub x.lo l.1; have := hx.1; grind) hW hq hy0 hk0
    have off1 := share_off w0 w1 (show ab (x.hi - l.1) ≤ 200000 by have := ab_sub x.hi l.1; have := hx.2; grind) hW hq hy1 hk1
    have scale : ∀ {p q : Rat}, p ≤ q → (p - l.1) / (r.1 - l.1) ≤ (q - l.1) / (r.1 - l.1) := fun h =>
      Rat.le_of_mul_le_mul_right (c := r.1 - l.1) (by rw [Rat.div_mul_cancel (by grind), Rat.div_mul_cancel (by grind)]; grind) W0
    have z0 : (l.1 - l.1) / (r.1 - l.1) = 0 := by rw [show l.1 - l.1 = 0 by grind, Rat.div_def]; grind
    have z1 : (r.1 - l.1) / (r.1 - l.1) = 1 := by rw [Rat.div_def, Rat.mul_inv_cancel _ (by grind)]
    have t0 := edge_low (scale r1) (by rw [z1]; decide) (by rw [z1]; exact Rat.le_refl) off0
    have t1 := edge_high (scale r0) (by rw [z0]; exact Rat.le_refl) off1 (by rw [z0]; decide)
    rw [z1] at t0; rw [z0] at t1
    have u4 : 0 ≤ 402 / 100 * u ∧ 402 / 100 * u ≤ 1 / 1000 := by decide +kernel
    have e0 := easeIn_off (Rat.le_trans (by decide +kernel) (vmax_2 k0' 0)) (show vmax k0' 0 ≤ 1001 / 1000 by unfold vmax; split <;> grind) hs0
    have e1 := easeIn_off (show -1 / 1000 ≤ vmin k1' 1 by unfold vmin; split <;> grind) (Rat.le_trans (vmin_2 k1' 1) (by decide +kernel)) hs1
    have p0 : 0 ≤ ease (vmax k0' 0) := Rat.mul_nonneg (sq_nonneg _) (by have : vmax k0' 0 ≤ 1001 / 1000 := by unfold vmax; split <;> grind
                                                                        grind)
    have p1 : 0 ≤ ease (vmin k1' 1) := Rat.mul_nonneg (sq_nonneg _) (by have := vmin_2 k1' 1; grind)
    have LO := end_off vmin_pick (fun _ _ _ _ _ => vmin_near) hM A.1 B.1 hl0 e0 e1 p0 p1 hm0 hm1 hlo.1
    have HI := end_off vmax_pick (fun _ _ _ _ _ => vmax_near) hM A.2 B.2 hh0 e0 e1 p0 p1 hn0 hn1 hhi.1
    rw [show v = ⟨lo, hi'⟩ from hv]
    refine ⟨⟨LO.2, HI.2⟩, fun V e X e0 hV hX g => ?_⟩
    obtain ⟨g0, g1⟩ := g.resolve_left ne
    have T := share_range g0 g1 (by grind)
    have E := ease_ends T (edge_low (scale hX.1) T.1 T.2 off0) (edge_high (scale hX.2) T.1 off1 T.2) u4.1
    have ML := (ends_mix E.1 E.2 (show ab (b.lo - a.lo) ≤ 8002 / 1000 by have := ab_sub b.lo a.lo; have := A.1; have := B.1; grind) (by grind)).1
    have MH := (ends_mix E.1 E.2 (show ab (b.hi - a.hi) ≤ 8002 / 1000 by have := ab_sub b.hi a.hi; have := A.2; have := B.2; grind) (by grind)).2
    have va := hV _ hN.1 _ ha; have vb := hV _ hN.2 _ hb
    rw [ite_eq_right ne]; unfold ramp; rw [clamp_same T]
    have ST := ease_range T
    generalize ease ((X - l.1) / (r.1 - l.1)) = Z at *
    have c0 := mix_le ST.1 ST.2 (show a.lo - V l.2 ≤ e by have := va.1; grind) (show b.lo - V r.2 ≤ e by have := vb.1; grind)
    have c1 := mix_le ST.1 ST.2 (show V l.2 - a.hi ≤ e by have := va.2; grind) (show V r.2 - b.hi ≤ e by have := vb.2; grind)
    have LO := ab_le.1 LO.1; have HI := ab_le.1 HI.1
    generalize vmin _ _ = P at *; generalize vmax (_ * _) _ = Q at *
    unfold Span.near knotErr; dsimp only
    have num : 3 / 2 * (402 / 100 * u) * (8002 / 1000) ≤ 49 * u := by decide +kernel
    constructor <;> grind
theorem below_mono {x y : Rat} (h : x ≤ y) : ∀ l : List Rat, below l x ≤ below l y
  | [] => Nat.le_refl _
  | a :: l => by
    have := below_mono h l
    unfold below at *; rw [List.takeWhile_cons, List.takeWhile_cons]
    by_cases c : a < x
    · simp [c, show a < y by grind]; exact this
    · simp [c]

/-- what is checked for a whole spline -/
def knotsFit (K : List Point) : Bool := (List.range (K.length + 1)).all (partFits K)

theorem part_kind (h0 : K ≠ []) (hi : i ≤ K.length) : i ≠ 0 ∧ i < K.length ∨ (knot K (rightOf K i)).2 = (knot K (leftOf i)).2 := by
  have : 0 < K.length := List.length_pos_iff.2 h0
  by_cases a : i = 0
  · subst a; exact Or.inr (by unfold rightOf; rw [ite_eq_left this]; rfl)
  · by_cases b : i < K.length
    · exact Or.inl ⟨a, b⟩
    · exact Or.inr (by unfold rightOf leftOf; rw [ite_eq_right b, ite_eq_right a])

theorem spot_range {X : Rat} (h0 : K ≠ []) : spotOf K X ≤ K.length ∧ ((spotOf K X = 0 ∨ (knot K (leftOf (spotOf K X))).1 ≤ X) ∧ (K.length ≤ spotOf K X ∨ X ≤ (knot K (rightOf K (spotOf K X))).1)) := by
  have len : (K.map (·.1)).length = K.length := List.length_map _
  have get : ∀ j < K.length, (K.map (·.1)).getD j 0 = (knot K j).1 := by intro j hj; unfold knot; simp [List.getD, hj]
  have a := below_le (K.map (·.1)) X
  rw [len] at a
  refine ⟨a, ?_, ?_⟩
  · by_cases c : spotOf K X = 0
    · exact Or.inl c
    · right
      have := below_lt (l := K.map (·.1)) (x := X) (j := spotOf K X - 1) (by unfold spotOf at *; omega)
      have p : 0 < K.length := List.length_pos_iff.2 h0
      rw [get _ (by unfold spotOf at *; omega)] at this
      unfold leftOf; rw [ite_eq_right c]; exact Rat.le_of_lt this
  · by_cases c : K.length ≤ spotOf K X
    · exact Or.inl c
    · right
      have := below_ge (l := K.map (·.1)) (x := X) (by rw [len]; unfold spotOf at c; omega)
      rw [get _ (by unfold spotOf at c; omega)] at this
      unfold rightOf; rw [ite_eq_left (by omega)]; exact this

theorem part_number (hK : ∀ p ∈ K, N p.2) (h0 : K ≠ []) (hi : i ≤ K.length) : N (knot K (leftOf i)).2 ∧ N (knot K (rightOf K i)).2 := by
  have p : 0 < K.length := List.length_pos_iff.2 h0
  have get : ∀ j < K.length, N (knot K j).2 := by
    intro j hj; unfold knot; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; exact hK _ (List.getElem_mem hj)
  exact ⟨get _ (by unfold leftOf; split <;> omega), get _ (by unfold rightOf; split <;> omega)⟩

theorem knotLoop_off (hM : 0 ≤ M ∧ M ≤ 4001 / 1000) (hK : ∀ p ∈ K, N p.2) (hf : knotsFit K = true) (h0 : K ≠ []) (hx : x.In 100000) (hc : ∀ c, N c → ∀ y, child c y → y.In M) : ∀ (n : Nat), i + n ≤ K.length → ∀ y, knotLoop all K x child i n y →
    (-(M + 102 * u) ≤ y.lo ∧ y.hi ≤ M + 102 * u) ∧ ∀ j, i ≤ j → j ≤ i + n → inPart K x j → ∃ v, knotRange all K x child j v ∧ y.lo ≤ v.lo ∧ v.hi ≤ y.hi := by
  have size : ∀ j ≤ K.length, inPart K x j → ∀ v, knotRange all K x child j v → -(M + 102 * u) ≤ v.lo ∧ v.hi ≤ M + 102 * u := by
    intro j hj hin v hv
    unfold knotsFit at hf; rw [List.all_eq_true] at hf
    have := (knotRange_off hM (part_number hK h0 hj) (hf j (List.mem_range.2 (by omega))) hx hin (part_kind h0 hj) hc hv).1
    exact ⟨(ab_le.1 this.1).1, (ab_le.1 this.2).2⟩
  intro n
  induction n with
  | zero =>
    intro hn y ⟨v, hv, hy⟩
    have hy : y = if inPart K x i then v else ⟨100000000, -100000000⟩ := hy
    by_cases c : inPart K x i
    · rw [ite_eq_left c] at hy; subst hy
      exact ⟨size i hn c _ hv, fun j h1 h2 _ => by have : j = i := by omega
                                                   subst this; exact ⟨y, hv, Rat.le_refl, Rat.le_refl⟩⟩
    · rw [ite_eq_right c] at hy; subst hy
      have : 102 * u ≤ 1 ∧ 0 ≤ 102 * u := by decide +kernel
      refine ⟨by constructor <;> (dsimp only; grind), fun j h1 h2 h3 => ?_⟩
      have : j = i := by omega
      subst this; exact absurd h3 c
  | succ n ih =>
    intro hn y ⟨z, hz, v, hv, hy⟩
    have ⟨I1, I2⟩ := ih (by omega) z hz
    have hy : y = if inPart K x (i + n + 1) then ⟨vmin z.lo v.lo, vmax z.hi v.hi⟩ else z := hy
    by_cases c : inPart K x (i + n + 1)
    · rw [ite_eq_left c] at hy; subst hy
      have s := size _ (by omega) c _ hv
      refine ⟨⟨by unfold vmin; dsimp only; split <;> grind, by unfold vmax; dsimp only; split <;> grind⟩, fun j h1 h2 h3 => ?_⟩
      by_cases e : j = i + n + 1
      · subst e; exact ⟨v, hv, vmin_2 _ _, vmax_2 _ _⟩
      · obtain ⟨w, w1, w2, w3⟩ := I2 j h1 (by omega) h3
        exact ⟨w, w1, Rat.le_trans (vmin_1 _ _) w2, Rat.le_trans w3 (vmax_1 _ _)⟩
    · rw [ite_eq_right c] at hy; subst hy
      refine ⟨I1, fun j h1 h2 h3 => ?_⟩
      by_cases e : j = i + n + 1
      · subst e; exact absurd h3 c
      · exact I2 j h1 (by omega) h3

/-- **What `knots_range` finds**: the spline is in the range, but for the error `e` of the ranges at its points and one more for the rounding -/
theorem knotsRange_off (hM : 0 ≤ M ∧ M ≤ 4001 / 1000) (hK : ∀ p ∈ K, N p.2) (hf : knotsFit K = true) (hr : rising K = true) (h0 : K ≠ []) (hx : x.In 100000) {x0 x1 : Rat} (l0 : x0 ≤ x.lo) (l1 : x.hi ≤ x1) (hc : ∀ c, N c → ∀ y, child c y → y.In M)
    (h : knotsRange all K x x0 x1 child v) {X : Rat} (hX : x.has X) :
    v.In (M + 102 * u) ∧ ∀ (V : Nat → Rat) (e : Rat), 0 ≤ e → (∀ c, N c → ∀ y, child c y → y.near e (V c)) → v.near (e + knotErr) (smooth V X K) := by
  have sp := spot_range (X := X) h0
  have hin : inPart K x (spotOf K X) := ⟨sp.2.1.imp id fun h => Rat.le_trans h hX.2, sp.2.2.imp id fun h => Rat.le_trans hX.1 h⟩
  have where' : (knot K (rightOf K (spotOf K X))).2 = (knot K (leftOf (spotOf K X))).2 ∨ ((knot K (leftOf (spotOf K X))).1 ≤ X ∧ X ≤ (knot K (rightOf K (spotOf K X))).1) := by
    rcases part_kind h0 sp.1 with a | a
    · exact Or.inr ⟨sp.2.1.resolve_left a.1, sp.2.2.resolve_left (by omega)⟩
    · exact Or.inl a
  have a : spotOf K x0 ≤ spotOf K X := below_mono (Rat.le_trans l0 hX.1) _
  have b : spotOf K X ≤ spotOf K x1 := below_mono (Rat.le_trans hX.2 l1) _
  have c : spotOf K x1 ≤ K.length := (spot_range h0).1
  have F := hf
  unfold knotsFit at F; rw [List.all_eq_true] at F
  have one := fun w hw => knotRange_off hM (v := w) (part_number hK h0 sp.1) (F (spotOf K X) (List.mem_range.2 (by omega))) hx hin (part_kind h0 sp.1) hc hw
  unfold knotsRange at h
  split at h
  · rename_i e
    rw [show spotOf K x0 = spotOf K X by omega] at h
    have := one v h
    exact ⟨this.1, fun V e e0 hV => by rw [smooth_part h0 hr]; exact this.2 V e X e0 hV hX where'⟩
  · obtain ⟨I1, I2⟩ := knotLoop_off hM hK hf h0 hx hc _ (by omega) v h
    obtain ⟨w, w1, w2, w3⟩ := I2 (spotOf K X) a (by omega) hin
    have := one w w1
    have s1 := ab_le.1 this.1.1; have s2 := ab_le.1 this.1.2
    refine ⟨⟨by rw [ab_le]; constructor <;> grind, by rw [ab_le]; constructor <;> grind⟩, fun V e e0 hV => ?_⟩
    have := this.2 V e X e0 hV hX where'
    rw [smooth_part h0 hr]; unfold Span.near at *; constructor <;> grind
end

end MeasureProof
