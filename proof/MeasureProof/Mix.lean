import MeasureProof.Ways

/-! # Rounding when going from one value to another

`mix_off` is for one `mixf` of cubiomes or `vlerp` of tile.c, and `mixes` for several of them inside each other. -/

namespace MeasureProof

theorem u_pos : 0 < u := by decide +kernel
theorem u_val : u = 1 / 16777216 := rfl

section
variable {m : Type → Type} [Monad m] (A : Arith m)

/-- `mixf` in lib/biomenoise.c and `vlerp` in tile.c: `a + t * (b - a)` -/
def mixf (t a b : Rat) : m Rat := do A.add a (← A.mul t (← A.sub b a))
end

theorem lerp_nonneg {t a b : Rat} (h0 : 0 ≤ t) (h1 : t ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ lerp t a b := by
  rw [lerp_eq]; exact Rat.add_nonneg (Rat.mul_nonneg (by grind) ha) (Rat.mul_nonneg h0 hb)
theorem lerp_mono {t a b a' b' : Rat} (h0 : 0 ≤ t) (h1 : t ≤ 1) (ha : a ≤ a') (hb : b ≤ b') : lerp t a b ≤ lerp t a' b' := by
  rw [lerp_eq, lerp_eq]
  have := Rat.mul_le_mul_of_nonneg_left ha (show 0 ≤ 1 - t by grind); have := Rat.mul_le_mul_of_nonneg_left hb h0; grind
theorem lerp_most {t a b m : Rat} (h0 : 0 ≤ t) (h1 : t ≤ 1) (ha : a ≤ m) (hb : b ≤ m) : lerp t a b ≤ m := by rw [lerp_eq]; exact mix_le h0 h1 ha hb

/-- a value `x` that should be `X`: that is at most `m`, and they are at most `e` units of 2^-24 apart -/
structure Off (x X m e : Rat) : Prop where
  most : ab X ≤ m
  off : ab (x - X) ≤ e * u

theorem Off.m0 {x X m e : Rat} (h : Off x X m e) : 0 ≤ m := Rat.le_trans (ab_nonneg X) h.most
theorem Off.e0 {x X m e : Rat} (h : Off x X m e) : 0 ≤ e := by
  have := Rat.le_trans (ab_nonneg _) h.off
  exact le_of_mul_le u_pos (by rw [Rat.mul_zero, Rat.mul_comm]; exact this)
theorem Off.more {x X m e m' e' : Rat} (h : Off x X m e) (hm : m ≤ m') (he : e ≤ e') : Off x X m' e' :=
  ⟨Rat.le_trans h.most hm, Rat.le_trans h.off (Rat.mul_le_mul_of_nonneg_right he (Rat.le_of_lt u_pos))⟩
theorem Off.abs {x X m e : Rat} (h : Off x X m e) : ab x ≤ m + e * u := by
  have := ab_add X (x - X); rw [show X + (x - X) = x by grind] at this; have := h.most; have := h.off; grind

/-- rounding a value once more -/
theorem Off.near {x X m e r : Rat} (h : Off x X m e) (hr : ab (r - x) ≤ u * ab x + 2 * speck) (he : e ≤ 10000) : Off r X m (e + m + 1 / 1000) := by
  refine ⟨h.most, ?_⟩
  have h1 := h.abs; have h2 := h.off; have h3 := h.m0; have h4 := h.e0
  have h6 := Rat.mul_le_mul_of_nonneg_left h1 (Rat.le_of_lt u_pos)
  have h7 := ab_via r x X
  rw [u_val] at *; unfold speck at hr; grind

/-- scales that the values can have: the amplitudes of all noises are in there -/
structure Scale (s : Rat) : Prop where
  lo : 1 / 2 ≤ s
  hi : s ≤ 10000

theorem Scale.one : Scale 1 := ⟨by decide +kernel, by decide +kernel⟩
theorem Scale.pos {s : Rat} (h : Scale s) : 0 < s := by have := h.lo; grind

/-- the same for numbers with a scale -/
theorem part_scaled {s x r : Rat} (hs : Scale s) (hr : r = s * x ∨ Rounds (s * x) r) (hx : ab x ≤ 100) : ab (r / s - x) ≤ u * ab x + 2 * speck := by
  have s0 := hs.pos
  have e1 : ab (s * x) = s * ab x := ab_mul_nonneg (Rat.le_of_lt s0)
  have h1 := near_of_exact hr (by rw [e1]; have := mul_le (Rat.le_of_lt s0) (show (0 : Rat) ≤ 100 by decide) hs.hi hx; grind)
  refine le_of_mul_le s0 ?_
  rw [← ab_mul_nonneg (Rat.le_of_lt s0), show s * (r / s - x) = r - s * x by
    have : r / s * s = r := Rat.div_mul_cancel (by grind)
    grind]
  rw [e1] at h1
  have := Rat.mul_le_mul_of_nonneg_right hs.lo (show 0 ≤ 2 * speck by decide +kernel); grind

/-- **One step**, for values with the scale `s`. `t` can be `et` units off and is at most `T`, and `a` and `b` can be `ea` and `eb` units off -/
theorem mix_off {s T t a b A B ma mb ea eb et r : Rat} (hs : Scale s) (h : mixf all t (s * a) (s * b) (s * r)) (T0 : 0 ≤ T) (T1 : T ≤ 1) (t0 : 0 ≤ et) (t1 : et ≤ 100) (ht : ab (t - T) ≤ et * u)
    (ha : Off a A ma ea) (hb : Off b B mb eb) (hm : ma + mb ≤ 8) (he : ea + eb ≤ 2000) :
    Off r (lerp T A B) (lerp T ma mb) (lerp T ea eb + (et + 2 * T) * (ma + mb) + lerp T ma mb + 1 / 16) := by
  obtain ⟨d', hd, p', hp, hr⟩ := h
  have hr := hr.near
  have back : ∀ x : Rat, s * (x / s) = x := fun x => by have := Rat.div_mul_cancel (a := x) (b := s) (by have := hs.pos; grind); grind
  have hd : Rounds (s * (b - a)) d' := by rw [show s * (b - a) = s * b - s * a by grind]; exact hd
  have hp : p' = s * (t * (d' / s)) ∨ Rounds (s * (t * (d' / s))) p' := by rw [show s * (t * (d' / s)) = t * (s * (d' / s)) by grind, back]; exact hp
  have hr : Rounds (s * (a + p' / s)) (s * r) := by rw [show s * (a + p' / s) = s * a + s * (p' / s) by grind, back]; exact hr
  have er : s * r / s = r := by rw [Rat.mul_comm]; exact Rat.mul_div_cancel (by have := hs.pos; grind)
  have near_d := fun h => part_scaled hs (Or.inr hd) h
  have near_p := fun h => part_scaled hs hp h
  have near_r := fun h => part_scaled hs (Or.inr hr) h
  rw [er] at near_r
  clear hd hp hr
  generalize d' / s = d at *
  generalize p' / s = p at *
  refine ⟨ab_lerp T0 T1 ha.most hb.most, ?_⟩
  have ma0 := ha.m0; have mb0 := hb.m0; have ea0 := ha.e0; have eb0 := hb.e0
  have oa := ha.off; have ob := hb.off
  have aA := ha.abs; have bB := hb.abs
  generalize hD : ma + mb = D at *
  -- b - a
  have h1 : ab (b - a) ≤ D + 2000 * u := by have := ab_sub b a; have := Rat.mul_le_mul_of_nonneg_right he (Rat.le_of_lt u_pos); grind
  have h2 := near_d (by rw [u_val] at h1; grind)
  have h3 : ab (d - (b - a)) ≤ D * u + 1 / 1000 * u := by
    have := Rat.mul_le_mul_of_nonneg_left h1 (Rat.le_of_lt u_pos)
    rw [u_val] at *; unfold speck at h2; grind
  have h4 : ab d ≤ 9 := by have := ab_add (b - a) (d - (b - a)); rw [show b - a + (d - (b - a)) = d by grind] at this; rw [u_val] at *; grind
  -- t
  have h5 : ab t ≤ T + 100 * u := by
    have := ab_add T (t - T); rw [show T + (t - T) = t by grind, ab_of_nonneg T0] at this
    have := Rat.mul_le_mul_of_nonneg_right t1 (Rat.le_of_lt u_pos); grind
  -- the product
  have h6 : ab (t * d) ≤ T * D + 1 / 1000 := by
    have a1 := ab_mul_le h5 (Rat.le_refl (a := ab d))
    have a2 : ab d ≤ D + 1 / 5000 := by have := ab_add (b - a) (d - (b - a)); rw [show b - a + (d - (b - a)) = d by grind] at this; rw [u_val] at *; grind
    have a3 := Rat.mul_le_mul_of_nonneg_left a2 T0
    have a4 := Rat.mul_le_mul_of_nonneg_left h4 (show 0 ≤ 100 * u by decide +kernel)
    rw [u_val] at *; grind
  have h7 : ab (p - t * d) ≤ T * D * u + 2 / 1000 * u := by
    have TD : T * D ≤ 8 := by have := mul_le T0 (show (0 : Rat) ≤ 8 by decide) T1 hm; grind
    have := near_p (by grind)
    have := Rat.mul_le_mul_of_nonneg_left h6 (Rat.le_of_lt u_pos)
    rw [u_val] at *; unfold speck at *; grind
  have h8 : ab (t * (d - (b - a))) ≤ T * D * u + 2 / 1000 * u := by
    have a1 := ab_mul_le h5 h3
    have a2 := Rat.mul_le_mul_of_nonneg_left hm (show 0 ≤ 100 * u * u by decide +kernel)
    have a3 := Rat.mul_le_mul_of_nonneg_right T1 (show 0 ≤ 1 / 1000 * u by decide +kernel)
    have e : (T + 100 * u) * (D * u + 1 / 1000 * u) = T * D * u + 100 * u * u * D + T * (1 / 1000 * u) + 100 * u * (1 / 1000 * u) := by grind
    rw [e] at a1; have : 100 * u * u * 8 + 1 * (1 / 1000 * u) + 100 * u * (1 / 1000 * u) ≤ 2 / 1000 * u := by decide +kernel
    grind
  have h9 : ab ((t - T) * (b - a)) ≤ et * D * u + 13 / 1000 * u := by
    have a1 := ab_mul_le ht h1
    have a2 := Rat.mul_le_mul_of_nonneg_right t1 (show 0 ≤ u * (2000 * u) by decide +kernel)
    have : 100 * (u * (2000 * u)) ≤ 13 / 1000 * u := by decide +kernel
    grind
  have h10 : ab (T * ((b - B) - (a - A)) + (a - A)) ≤ lerp T ea eb * u := by
    have a1 := ab_lerp T0 T1 oa ob
    rw [show lerp T (a - A) (b - B) = T * ((b - B) - (a - A)) + (a - A) by unfold lerp; grind, show lerp T (ea * u) (eb * u) = lerp T ea eb * u by unfold lerp; grind] at a1
    exact a1
  -- the sum
  have h11 : ab (a + p - lerp T A B) ≤ (lerp T ea eb + (et + 2 * T) * D + 17 / 1000) * u := by
    have e : a + p - lerp T A B = (p - t * d) + t * (d - (b - a)) + (t - T) * (b - a) + (T * ((b - B) - (a - A)) + (a - A)) := by unfold lerp; grind
    rw [e]
    have a1 := ab_add (p - t * d + t * (d - (b - a)) + (t - T) * (b - a)) (T * ((b - B) - (a - A)) + (a - A))
    have a2 := ab_add (p - t * d + t * (d - (b - a))) ((t - T) * (b - a)); have a3 := ab_add (p - t * d) (t * (d - (b - a)))
    grind
  have E : lerp T ea eb + (et + 2 * T) * D + 17 / 1000 ≤ 10000 := by
    have a1 := lerp_most T0 T1 (show ea ≤ 2000 by grind) (show eb ≤ 2000 by grind)
    have a2 := mul_le (a := et + 2 * T) (b := 102) (c := D) (d := 8) (by grind) (by decide) (by grind) hm; grind
  have := (Off.near (X := lerp T A B) (m := lerp T ma mb) ⟨ab_lerp T0 T1 ha.most hb.most, h11⟩ (near_r (by
    have a1 := ab_add a p; have a2 := ab_add (t * d) (p - t * d); rw [show t * d + (p - t * d) = p by grind] at a2
    have TD : T * D ≤ 8 := by have := mul_le T0 (show (0 : Rat) ≤ 8 by decide) T1 hm; grind
    rw [u_val] at *; grind)) E).off
  refine Rat.le_trans this (Rat.mul_le_mul_of_nonneg_right ?_ (Rat.le_of_lt u_pos)); grind

end MeasureProof
