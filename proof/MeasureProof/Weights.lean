import MeasureProof.Noise

/-! # The weights of the lattice lines

On a plane, a noise is a sum over the lattice points `(i, j)` of `a xt(x - i) wt(z - j) + b wt(x - i) xt(z - j) + c wt(x - i) wt(z - j)`. Here are the
functions `wt` and `xt` with their first two derivatives, and what is needed about them. -/

namespace MeasureProof

/-! ## More about slopes -/

theorem Slope.affine {a b c d p q : Rat} {f f' : Rat → Rat} (hf : Slope c d f f') (h : ∀ u, a ≤ u → u ≤ b → c ≤ p + q * u ∧ p + q * u ≤ d) :
    Slope a b (fun u => f (p + q * u)) fun u => q * f' (p + q * u) := by
  obtain ⟨K, k0, k1, k2⟩ := hf
  have q0 := ab_nonneg q; have qq := Rat.mul_nonneg q0 q0
  have t1 := Rat.mul_nonneg q0 k0; have t2 := Rat.mul_nonneg qq k0
  refine ⟨K + ab q * K + ab q * ab q * K, by grind, fun u h1 h2 => ?_, fun u v h1 h2 h3 h4 => ?_⟩
  · have hu := h u h1 h2
    have r := k1 _ hu.1 hu.2
    have := Rat.mul_le_mul_of_nonneg_left r.2 q0
    rw [ab_mul]; grind
  · have hu := h u h1 h2; have hv := h v h3 h4
    have r := k2 _ _ hu.1 hu.2 hv.1 hv.2
    rw [show f (p + q * v) - f (p + q * u) - q * f' (p + q * u) * (v - u) = f (p + q * v) - f (p + q * u) - f' (p + q * u) * (p + q * v - (p + q * u)) by grind]
    have e : (p + q * v - (p + q * u)) * (p + q * v - (p + q * u)) = ab q * ab q * ((v - u) * (v - u)) := by
      have : ab q * ab q = q * q := by rw [← ab_mul, ab_of_nonneg (sq_nonneg q)]
      rw [this]; grind
    rw [e] at r
    have s := sq_nonneg (v - u)
    have := Rat.mul_nonneg k0 s; have := Rat.mul_nonneg t1 s
    grind

/-- the slopes at two places are not further apart than a constant times the distance -/
theorem slopes_near {f f' : Rat → Rat} {N p q : Rat} (h1 : ab (f p - f q - f' q * (p - q)) ≤ N * ((p - q) * (p - q)))
    (h2 : ab (f q - f p - f' p * (q - p)) ≤ N * ((q - p) * (q - p))) : ab (f' p - f' q) ≤ 2 * N * ab (p - q) := by
  have h := ab_add (f p - f q - f' q * (p - q)) (f q - f p - f' p * (q - p))
  rw [show f p - f q - f' q * (p - q) + (f q - f p - f' p * (q - p)) = (f' p - f' q) * (p - q) by grind, ab_mul] at h
  have e : ab (p - q) * ab (p - q) = (p - q) * (p - q) := by rw [← ab_mul, ab_of_nonneg (sq_nonneg _)]
  have e' : (q - p) * (q - p) = (p - q) * (p - q) := by grind
  rw [e', ← e] at h2; rw [← e] at h1
  rcases Rat.le_iff_lt_or_eq.1 (ab_nonneg (p - q)) with h0 | h0
  · have h3 : ab (f' p - f' q) * ab (p - q) ≤ 2 * N * ab (p - q) * ab (p - q) := by grind
    have h4 := Rat.mul_le_mul_of_nonneg_right h3 (Rat.le_of_lt (Rat.inv_pos.2 h0))
    rwa [Rat.mul_assoc, Rat.mul_inv_cancel _ (by grind), Rat.mul_one, Rat.mul_assoc _ _ (ab (p - q))⁻¹, Rat.mul_inv_cancel _ (by grind), Rat.mul_one] at h4
  · have : p = q := by have := le_ab (p - q); have := neg_le_ab (p - q); grind
    rw [← h0, this, show f' q - f' q = 0 by grind, ab_zero]; grind

theorem glue_step {f f' : Rat → Rat} {K M b u v : Rat} (k0 : 0 ≤ K) (m0 : 0 ≤ M) (hs : 0 ≤ (b - u) * (v - b))
    (h1 : ab (f b - f u - f' u * (b - u)) ≤ K * ((b - u) * (b - u))) (h2 : ab (f u - f b - f' b * (u - b)) ≤ K * ((u - b) * (u - b)))
    (h3 : ab (f v - f b - f' b * (v - b)) ≤ M * ((v - b) * (v - b))) : ab (f v - f u - f' u * (v - u)) ≤ (K + M) * ((v - u) * (v - u)) := by
  have h4 := Rat.mul_le_mul_of_nonneg_right (slopes_near h1 h2) (ab_nonneg (v - b))
  rw [← ab_mul, Rat.mul_assoc, ← ab_mul, ab_of_nonneg hs] at h4
  have b1 := ab_add (f v - f b - f' b * (v - b)) (f b - f u - f' u * (b - u))
  have b2 := ab_add (f v - f b - f' b * (v - b) + (f b - f u - f' u * (b - u))) ((f' b - f' u) * (v - b))
  rw [show f v - f b - f' b * (v - b) + (f b - f u - f' u * (b - u)) + (f' b - f' u) * (v - b) = f v - f u - f' u * (v - u) by grind] at b2
  have e : (v - u) * (v - u) = (b - u) * (b - u) + 2 * ((b - u) * (v - b)) + (v - b) * (v - b) := by grind
  rw [e]
  have p1 := Rat.mul_nonneg k0 (sq_nonneg (v - b)); have p2 := Rat.mul_nonneg m0 (sq_nonneg (b - u)); have p3 := Rat.mul_nonneg m0 hs
  generalize (b - u) * (b - u) = x1 at *; generalize (v - b) * (v - b) = x2 at *; generalize (b - u) * (v - b) = x3 at *
  generalize ab (f v - f b - f' b * (v - b) + (f b - f u - f' u * (b - u))) = y1 at *
  generalize ab (f v - f b - f' b * (v - b)) = y2 at *; generalize ab (f b - f u - f' u * (b - u)) = y3 at *
  generalize ab ((f' b - f' u) * (v - b)) = y4 at *; generalize ab (f v - f u - f' u * (v - u)) = y5 at *
  clear h2 e hs
  grind

theorem Slope.glue {a b c : Rat} {f f' : Rat → Rat} (hf : Slope a b f f') (hg : Slope b c f f') (hab : a ≤ b) (hbc : b ≤ c) : Slope a c f f' := by
  obtain ⟨K, k0, k1, k2⟩ := hf; obtain ⟨M, m0, m1, m2⟩ := hg
  refine ⟨K + M, by grind, fun u h1 h2 => ?_, fun u v h1 h2 h3 h4 => ?_⟩
  · rcases Rat.le_total (a := u) (b := b) with h | h
    · have := k1 u h1 h; grind
    · have := m1 u h h2; grind
  · have s := sq_nonneg (v - u)
    have t1 := Rat.mul_nonneg k0 s; have t2 := Rat.mul_nonneg m0 s
    rcases Rat.le_total (a := u) (b := b) with h | h <;> rcases Rat.le_total (a := v) (b := b) with h' | h'
    · have := k2 u v h1 h h3 h'; clear k1 k2 m1 m2; grind
    · exact glue_step k0 m0 (Rat.mul_nonneg (by grind) (by grind)) (k2 u b h1 h hab Rat.le_refl) (k2 b u hab Rat.le_refl h1 h) (m2 b v Rat.le_refl hbc h' h4)
    · have := glue_step m0 k0 (b := b) (u := u) (v := v) (by have := Rat.mul_nonneg (show 0 ≤ u - b by grind) (show 0 ≤ b - v by grind); grind)
        (m2 u b h h2 Rat.le_refl hbc) (m2 b u Rat.le_refl hbc h h2) (k2 b v hab Rat.le_refl h3 h')
      rwa [Rat.add_comm K M]
    · have := m2 u v h h2 h' h4; clear k1 k2 m1 m2; grind

/-! ## The weights -/

def fade1 (t : Rat) : Rat := 30 * (t * t) * ((1 - t) * (1 - t))
def fade2 (t : Rat) : Rat := 60 * t * (1 - t) * (1 - 2 * t)

/-- the weight of a lattice line that is `v` behind -/
def wt (v : Rat) : Rat := if v ≤ -1 then 0 else if v ≤ 0 then fade (1 + v) else if v ≤ 1 then fade (1 - v) else 0
def wt1 (v : Rat) : Rat := if v ≤ -1 then 0 else if v ≤ 0 then fade1 (1 + v) else if v ≤ 1 then -fade1 (1 - v) else 0
def wt2 (v : Rat) : Rat := if v ≤ -1 then 0 else if v ≤ 0 then fade2 (1 + v) else if v ≤ 1 then fade2 (1 - v) else 0
/-- the same times the distance -/
def xt (v : Rat) : Rat := v * wt v
def xt1 (v : Rat) : Rat := wt v + v * wt1 v
def xt2 (v : Rat) : Rat := 2 * wt1 v + v * wt2 v

theorem fade_0 : fade 0 = 0 := by unfold fade; grind
theorem fade_1 : fade 1 = 1 := by unfold fade; grind
theorem fade1_0 : fade1 0 = 0 := by unfold fade1; grind
theorem fade1_1 : fade1 1 = 0 := by unfold fade1; grind
theorem fade2_0 : fade2 0 = 0 := by unfold fade2; grind
theorem fade2_1 : fade2 1 = 0 := by unfold fade2; grind

theorem wt_low {v : Rat} (h : v ≤ -1) : wt v = 0 ∧ wt1 v = 0 ∧ wt2 v = 0 := by unfold wt wt1 wt2; grind
theorem wt_high {v : Rat} (h : 1 ≤ v) : wt v = 0 ∧ wt1 v = 0 ∧ wt2 v = 0 := by
  rcases Rat.le_iff_lt_or_eq.1 h with h | h
  · unfold wt wt1 wt2; grind
  · subst h
    have e : (1 : Rat) - 1 = 0 := by grind
    unfold wt wt1 wt2; rw [e, fade_0, fade1_0, fade2_0]; grind
theorem wt_before {v : Rat} (h0 : -1 ≤ v) (h1 : v ≤ 0) : wt v = fade (1 + v) ∧ wt1 v = fade1 (1 + v) ∧ wt2 v = fade2 (1 + v) := by
  rcases Rat.le_iff_lt_or_eq.1 h0 with h | h
  · unfold wt wt1 wt2; grind
  · subst h
    have e : (1 : Rat) + -1 = 0 := by grind
    rw [e, fade_0, fade1_0, fade2_0]; exact wt_low Rat.le_refl
theorem wt_after {v : Rat} (h0 : 0 ≤ v) (h1 : v ≤ 1) : wt v = fade (1 - v) ∧ wt1 v = -fade1 (1 - v) ∧ wt2 v = fade2 (1 - v) := by
  rcases Rat.le_iff_lt_or_eq.1 h0 with h | h
  · unfold wt wt1 wt2; grind
  · subst h
    have e : (1 : Rat) - 0 = 1 := by grind
    have e' : (1 : Rat) + 0 = 1 := by grind
    have := wt_before (v := 0) (by grind) Rat.le_refl
    rw [e'] at this; rw [e, this.1, this.2.1, this.2.2, fade1_1]; grind

/-- without the negative places: `fade (1 - v) = 1 - fade v` -/
theorem wt_after' {v : Rat} (h0 : 0 ≤ v) (h1 : v ≤ 1) : wt v = 1 - fade v := by rw [(wt_after h0 h1).1, fade_refl]

theorem fade_slope (a b : Rat) (h : a ≤ b) : Slope a b fade fade1 := by
  have i : Slope a b (fun u => u) fun _ => 1 := Slope.id
  have c := fun r => Slope.const (a := a) (b := b) r
  refine Slope.congr ((((i.mul i h).mul i h).mul ((i.mul (((i.mul (c 6) h).sub (c 15) h)) h).add (c 10)) h)) (fun u _ _ => rfl) fun u _ _ => ?_
  unfold fade1; grind

theorem fade1_slope (a b : Rat) (h : a ≤ b) : Slope a b fade1 fade2 := by
  have i : Slope a b (fun u => u) fun _ => 1 := Slope.id
  have c := fun r => Slope.const (a := a) (b := b) r
  refine Slope.congr (((c 30).mul (i.mul i h) h).mul (((c 1).sub i h).mul ((c 1).sub i h) h) h) (fun u _ _ => rfl) fun u _ _ => ?_
  unfold fade2; grind

/-- in four pieces -/
theorem pieces {a b : Rat} {f f' : Rat → Rat}
    (h1 : ∀ c d, c ≤ d → d ≤ -1 → Slope c d f f') (h2 : Slope (-1) 0 f f') (h3 : Slope 0 1 f f') (h4 : ∀ c d, c ≤ d → 1 ≤ c → Slope c d f f') : Slope a b f f' := by
  -- a piece that is large enough, and then the part from a to b
  have lo : ∃ c, c ≤ a ∧ c ≤ -1 := by
    rcases Rat.le_total (a := a) (b := -1) with h | h
    · exact ⟨a, Rat.le_refl, h⟩
    · exact ⟨-1, h, Rat.le_refl⟩
  have hi : ∃ d, b ≤ d ∧ 1 ≤ d := by
    rcases Rat.le_total (a := b) (b := 1) with h | h
    · exact ⟨1, h, Rat.le_refl⟩
    · exact ⟨b, Rat.le_refl, h⟩
  obtain ⟨c, c1, c2⟩ := lo; obtain ⟨d, d1, d2⟩ := hi
  exact ((((h1 c (-1) c2 Rat.le_refl).glue h2 c2 (by grind)).glue h3 (by grind) (by grind)).glue (h4 1 d d2 Rat.le_refl) (by grind) d2).part c1 d1

theorem wt_slope {a b : Rat} (_ : a ≤ b) : Slope a b wt wt1 := by
  refine pieces (fun c d _ h => ?_) ?_ ?_ fun c d _ h => ?_
  · exact (Slope.const 0).congr (fun u _ h2 => (wt_low (Rat.le_trans h2 h)).1.symm) fun u _ h2 => (wt_low (Rat.le_trans h2 h)).2.1.symm
  · refine ((fade_slope 0 1 (by grind)).affine (p := 1) (q := 1) fun u h1 h2 => by grind).congr (fun u h1 h2 => ?_) fun u h1 h2 => ?_
    · rw [(wt_before h1 h2).1, Rat.one_mul]
    · rw [(wt_before h1 h2).2.1, Rat.one_mul, Rat.one_mul]
  · refine ((fade_slope 0 1 (by grind)).affine (p := 1) (q := -1) fun u h1 h2 => by grind).congr (fun u h1 h2 => ?_) fun u h1 h2 => ?_
    · rw [(wt_after h1 h2).1, show 1 + -1 * u = 1 - u by grind]
    · rw [(wt_after h1 h2).2.1, show 1 + -1 * u = 1 - u by grind]; grind
  · exact (Slope.const 0).congr (fun u h1 _ => (wt_high (Rat.le_trans h h1)).1.symm) fun u h1 _ => (wt_high (Rat.le_trans h h1)).2.1.symm

theorem wt1_slope {a b : Rat} (_ : a ≤ b) : Slope a b wt1 wt2 := by
  refine pieces (fun c d _ h => ?_) ?_ ?_ fun c d _ h => ?_
  · exact (Slope.const 0).congr (fun u _ h2 => (wt_low (Rat.le_trans h2 h)).2.1.symm) fun u _ h2 => (wt_low (Rat.le_trans h2 h)).2.2.symm
  · refine ((fade1_slope 0 1 (by grind)).affine (p := 1) (q := 1) fun u h1 h2 => by grind).congr (fun u h1 h2 => ?_) fun u h1 h2 => ?_
    · rw [(wt_before h1 h2).2.1, Rat.one_mul]
    · rw [(wt_before h1 h2).2.2, Rat.one_mul, Rat.one_mul]
  · refine (((fade1_slope 0 1 (by grind)).affine (p := 1) (q := -1) fun u h1 h2 => by grind).smul (-1) (by grind)).congr (fun u h1 h2 => ?_) fun u h1 h2 => ?_
    · rw [(wt_after h1 h2).2.1, show 1 + -1 * u = 1 - u by grind]; grind
    · rw [(wt_after h1 h2).2.2, show 1 + -1 * u = 1 - u by grind]; grind
  · exact (Slope.const 0).congr (fun u h1 _ => (wt_high (Rat.le_trans h h1)).2.1.symm) fun u h1 _ => (wt_high (Rat.le_trans h h1)).2.2.symm

theorem xt_slope {a b : Rat} (h : a ≤ b) : Slope a b xt xt1 :=
  (Slope.id.mul (wt_slope h) h).congr (fun _ _ _ => rfl) fun u _ _ => by unfold xt1; grind

theorem xt1_slope {a b : Rat} (h : a ≤ b) : Slope a b xt1 xt2 :=
  ((wt_slope h).add (Slope.id.mul (wt1_slope h) h)).congr (fun _ _ _ => rfl) fun u _ _ => by unfold xt2; grind

end MeasureProof
