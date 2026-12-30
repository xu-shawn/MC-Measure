import MeasureProof.Gap
import MeasureProof.Tables

/-! # The table `OFF` in tile.c: how it is checked

`rowOk` goes through the 32 bins of a row, for one distance between nodes. A bin reaches from `b / 64` to `(b + 1) / 64` of a lattice cell, and
2^-20 further on both sides because the C code finds the bin with a rounded number. `off_row` says what it means. The second half of a lattice
cell is the first one turned around (`gap_turn`). -/

namespace MeasureProof

/-! ## No lattice line near the nodes -/

/-- the error of a polynomial of degree 6: what is over degree 4 stays -/
theorem miss_poly {g : Rat → Rat} {t s x a0 a1 a2 a3 a4 a5 a6 : Rat}
    (h : ∀ y, -2 ≤ y → y ≤ 2 → g (t + s * y) = a0 + y * (a1 + y * (a2 + y * (a3 + y * (a4 + y * (a5 + y * a6)))))) (x0 : -2 ≤ x) (x1 : x ≤ 2) :
    miss g t s x = (a5 + a6 * x) * omega x := by
  have c0 : ((0 : Nat) : Rat) - 2 = -2 := by decide +kernel
  have c1 : ((1 : Nat) : Rat) - 2 = -1 := by decide +kernel
  have c2 : ((2 : Nat) : Rat) - 2 = 0 := by decide +kernel
  have c3 : ((3 : Nat) : Rat) - 2 = 1 := by decide +kernel
  have c4 : ((4 : Nat) : Rat) - 2 = 2 := by decide +kernel
  unfold miss through
  rw [sum5, c0, c1, c2, c3, c4, h x x0 x1, h (-2) (by decide) (by decide), h (-1) (by decide) (by decide), h 0 (by decide) (by decide),
    h 1 (by decide) (by decide), h 2 (by decide) (by decide)]
  unfold lag omega; grind

/-- when all nodes are between the lines 0 and 1 -/
theorem gap_smooth {t s x : Rat} (s0 : 0 ≤ s) (h0 : 2 * s ≤ t) (h1 : t + 2 * s ≤ 1) (x0 : -2 ≤ x) (x1 : x ≤ 2) :
    fault t s x = s * s * s * s * s * ab (omega x) * (12 + ab (6 * s * x + 36 * t - 15) + ab (6 * s * x + 36 * t - 15 - 6)) := by
  have z : ((0 : Nat) : Rat) = 0 := rfl; have o : ((1 : Nat) : Rat) = 1 := rfl; have tw : ((2 : Nat) : Rat) = 2 := rfl; have th : ((3 : Nat) : Rat) = 3 := rfl
  have inside : ∀ y, -2 ≤ y → y ≤ 2 → 0 ≤ t + s * y ∧ t + s * y ≤ 1 := by
    intro y y0 y1
    have := Rat.mul_nonneg s0 (show 0 ≤ 2 - y by grind); have := Rat.mul_nonneg s0 (show 0 ≤ y + 2 by grind)
    constructor <;> grind
  have near : ∀ y, -2 ≤ y → y ≤ 2 → wt (t + s * y + 1 - (1 : Nat)) = 1 - fade (t + s * y) ∧ wt (t + s * y + 1 - (2 : Nat)) = fade (t + s * y) := by
    intro y y0 y1
    have i := inside y y0 y1
    have n := line_near (i := 1) (u := t + s * y + 1) (by rw [o]; grind) (by rw [o]; grind)
    have e : t + s * y + 1 - ((1 : Nat) : Rat) = t + s * y := by rw [o]; grind
    refine ⟨?_, ?_⟩
    · have := n.1; rw [e] at this ⊢; exact this
    · have := n.2.2.2.1; rwa [e] at this
  have far : ∀ (l : Nat), l ≠ 1 → l ≠ 2 → ∀ y, -2 ≤ y → y ≤ 2 → wt (t + s * y + 1 - l) = 0 ∧ xt (t + s * y + 1 - l) = 0 := by
    intro l l1 l2 y y0 y1
    have i := inside y y0 y1
    have n := line_far (i := 1) (k := l) (u := t + s * y + 1) (by rw [o]; grind) (by rw [o]; grind) l1 l2
    exact ⟨n.1, n.2.2.2.1⟩
  -- fade (t + s y) in powers of y
  have none : ∀ (g : Rat → Rat), (∀ y, -2 ≤ y → y ≤ 2 → g (t + s * y) = 0) → miss g t s x = 0 := by
    intro g hg
    rw [miss_poly (a0 := 0) (a1 := 0) (a2 := 0) (a3 := 0) (a4 := 0) (a5 := 0) (a6 := 0) (fun y y0 y1 => by rw [hg y y0 y1]; grind) x0 x1]; grind
  have w1 : miss (fun v => wt (v + 1 - (1 : Nat))) t s x = -(6 * (s * s * s * s * s)) * omega x := by
    rw [miss_poly (a0 := 1 - fade t) (a1 := -(s * fade1 t)) (a2 := -(s * s * (30 * t - 90 * (t * t) + 60 * (t * t * t))))
      (a3 := -(s * s * s * (10 - 60 * t + 60 * (t * t)))) (a4 := -(s * s * s * s * (30 * t - 15))) (a5 := -(6 * (s * s * s * s * s))) (a6 := 0)
      (fun y y0 y1 => by show wt (t + s * y + 1 - (1 : Nat)) = _; rw [(near y y0 y1).1]; unfold fade fade1; grind) x0 x1]; grind
  have w2 : miss (fun v => wt (v + 1 - (2 : Nat))) t s x = 6 * (s * s * s * s * s) * omega x := by
    rw [miss_poly (a0 := fade t) (a1 := s * fade1 t) (a2 := s * s * (30 * t - 90 * (t * t) + 60 * (t * t * t)))
      (a3 := s * s * s * (10 - 60 * t + 60 * (t * t))) (a4 := s * s * s * s * (30 * t - 15)) (a5 := 6 * (s * s * s * s * s)) (a6 := 0)
      (fun y y0 y1 => by show wt (t + s * y + 1 - (2 : Nat)) = _; rw [(near y y0 y1).2]; unfold fade fade1; grind) x0 x1]; grind
  -- v fade v
  have e2 : ∀ y, (t + s * y) * fade (t + s * y) = t * fade t + y * (s * (fade t + t * fade1 t) + y * (s * s * (60 * (t * t) - 150 * (t * t * t) + 90 * (t * t * t * t)) +
      y * (s * s * s * (40 * t - 150 * (t * t) + 120 * (t * t * t)) + y * (s * s * s * s * (10 - 75 * t + 90 * (t * t)) + y * (s * s * s * s * s * (36 * t - 15) + y * (6 * (s * s * s * s * s * s))))))) := by
    intro y; unfold fade fade1; grind
  have x1' : miss (fun v => xt (v + 1 - (1 : Nat))) t s x = -(s * s * s * s * s * (36 * t - 15) + 6 * (s * s * s * s * s * s) * x) * omega x := by
    rw [miss_poly (a0 := t - t * fade t) (a1 := s - s * (fade t + t * fade1 t))
      (a2 := -(s * s * (60 * (t * t) - 150 * (t * t * t) + 90 * (t * t * t * t))))
      (a3 := -(s * s * s * (40 * t - 150 * (t * t) + 120 * (t * t * t)))) (a4 := -(s * s * s * s * (10 - 75 * t + 90 * (t * t))))
      (a5 := -(s * s * s * s * s * (36 * t - 15))) (a6 := -(6 * (s * s * s * s * s * s)))
      (fun y y0 y1 => by
        show xt (t + s * y + 1 - (1 : Nat)) = _
        unfold xt; rw [(near y y0 y1).1, show t + s * y + 1 - ((1 : Nat) : Rat) = t + s * y by rw [o]; grind,
          show (t + s * y) * (1 - fade (t + s * y)) = t + s * y - (t + s * y) * fade (t + s * y) by grind, e2]; grind) x0 x1]; grind
  have x2' : miss (fun v => xt (v + 1 - (2 : Nat))) t s x = (s * s * s * s * s * (36 * t - 15) + 6 * (s * s * s * s * s * s) * x - 6 * (s * s * s * s * s)) * omega x := by
    rw [miss_poly (a0 := t * fade t - fade t) (a1 := s * (fade t + t * fade1 t) - s * fade1 t)
      (a2 := s * s * (60 * (t * t) - 150 * (t * t * t) + 90 * (t * t * t * t)) - s * s * (30 * t - 90 * (t * t) + 60 * (t * t * t)))
      (a3 := s * s * s * (40 * t - 150 * (t * t) + 120 * (t * t * t)) - s * s * s * (10 - 60 * t + 60 * (t * t)))
      (a4 := s * s * s * s * (10 - 75 * t + 90 * (t * t)) - s * s * s * s * (30 * t - 15))
      (a5 := s * s * s * s * s * (36 * t - 15) - 6 * (s * s * s * s * s)) (a6 := 6 * (s * s * s * s * s * s))
      (fun y y0 y1 => by
        show xt (t + s * y + 1 - (2 : Nat)) = _
        have ef : fade (t + s * y) = fade t + y * (s * fade1 t + y * (s * s * (30 * t - 90 * (t * t) + 60 * (t * t * t)) + y * (s * s * s * (10 - 60 * t + 60 * (t * t)) +
            y * (s * s * s * s * (30 * t - 15) + y * (6 * (s * s * s * s * s)))))) := by unfold fade fade1; grind
        unfold xt; rw [(near y y0 y1).2, show t + s * y + 1 - ((2 : Nat) : Rat) = t + s * y - 1 by rw [tw]; grind,
          show (t + s * y - 1) * fade (t + s * y) = (t + s * y) * fade (t + s * y) - fade (t + s * y) by grind, e2, ef]; grind) x0 x1]; grind
  have s5 : 0 ≤ s * s * s * s * s := Rat.mul_nonneg (Rat.mul_nonneg (mul_nonneg3 s0 s0 s0) s0) s0
  unfold fault
  rw [sum4, w1, w2, x1', x2', none _ fun y y0 y1 => (far 0 (by omega) (by omega) y y0 y1).1, none _ fun y y0 y1 => (far 0 (by omega) (by omega) y y0 y1).2,
    none _ fun y y0 y1 => (far 3 (by omega) (by omega) y y0 y1).1, none _ fun y y0 y1 => (far 3 (by omega) (by omega) y y0 y1).2, ab_zero,
    show -(6 * (s * s * s * s * s)) * omega x = s * s * s * s * s * (-(6 * omega x)) by grind, show 6 * (s * s * s * s * s) * omega x = s * s * s * s * s * (6 * omega x) by grind,
    show -(s * s * s * s * s * (36 * t - 15) + 6 * (s * s * s * s * s * s) * x) * omega x = s * s * s * s * s * -((6 * s * x + 36 * t - 15) * omega x) by grind,
    show (s * s * s * s * s * (36 * t - 15) + 6 * (s * s * s * s * s * s) * x - 6 * (s * s * s * s * s)) * omega x = s * s * s * s * s * ((6 * s * x + 36 * t - 15 - 6) * omega x) by grind,
    ab_mul_nonneg s5, ab_mul_nonneg s5, ab_mul_nonneg s5, ab_mul_nonneg s5, ab_neg, ab_neg, ab_mul_nonneg (show (0 : Rat) ≤ 6 by decide), ab_mul, ab_mul]
  grind

/-! ## The other half of a lattice cell -/

theorem wt_neg (v : Rat) : wt (-v) = wt v := by
  rcases Rat.le_total (a := v) (b := -1) with h | h
  · rw [(wt_low h).1, (wt_high (by grind)).1]
  · rcases Rat.le_total (a := v) (b := 0) with h' | h'
    · rw [(wt_before h h').1, (wt_after (by grind) (by grind)).1]; congr 1; grind
    · rcases Rat.le_total (a := v) (b := 1) with h2 | h2
      · rw [(wt_after h' h2).1, (wt_before (by grind) (by grind)).1]; congr 1; grind
      · rw [(wt_high h2).1, (wt_low (by grind)).1]

theorem xt_neg (v : Rat) : xt (-v) = -xt v := by unfold xt; rw [wt_neg]; grind

theorem gap_turn (t s x : Rat) : fault (1 - t) s (-x) = fault t s x := by
  have c0 : ((0 : Nat) : Rat) = 0 := rfl; have c1 : ((1 : Nat) : Rat) = 1 := rfl; have c2 : ((2 : Nat) : Rat) = 2 := rfl
  have c3 : ((3 : Nat) : Rat) = 3 := rfl; have c4 : ((4 : Nat) : Rat) = 4 := rfl
  have l0 : lag 0 (-x) = lag 4 x := by unfold lag; grind
  have l1 : lag 1 (-x) = lag 3 x := by unfold lag; grind
  have l2 : lag 2 (-x) = lag 2 x := by unfold lag; grind
  have l3 : lag 3 (-x) = lag 1 x := by unfold lag; grind
  have l4 : lag 4 (-x) = lag 0 x := by unfold lag; grind
  have e : ∀ y l l' : Rat, l + l' = 3 → 1 - t + s * -y + 1 - l = -(t + s * y + 1 - l') := by intros; grind
  have key : ∀ (g : Rat → Rat) (c : Rat), (∀ v, g (-v) = c * g v) → ∀ l l' : Nat, (l : Rat) + l' = 3 → miss (fun v => g (v + 1 - l)) (1 - t) s (-x) = c * miss (fun v => g (v + 1 - l')) t s x := by
    intro g c hg l l' hl
    unfold miss through
    rw [sum5, sum5, c0, c1, c2, c3, c4, l0, l1, l2, l3, l4]
    dsimp only
    rw [e x l l' hl, hg, show (1 - t + s * ((0 : Rat) - 2) + 1 - l) = -(t + s * (4 - 2) + 1 - l') by grind, hg,
      show (1 - t + s * ((1 : Rat) - 2) + 1 - l) = -(t + s * (3 - 2) + 1 - l') by grind, hg,
      show (1 - t + s * ((2 : Rat) - 2) + 1 - l) = -(t + s * (2 - 2) + 1 - l') by grind, hg,
      show (1 - t + s * ((3 : Rat) - 2) + 1 - l) = -(t + s * (1 - 2) + 1 - l') by grind, hg,
      show (1 - t + s * ((4 : Rat) - 2) + 1 - l) = -(t + s * (0 - 2) + 1 - l') by grind, hg]
    grind
  have w : ∀ l l' : Nat, (l : Rat) + l' = 3 → miss (fun v => wt (v + 1 - l)) (1 - t) s (-x) = 1 * miss (fun v => wt (v + 1 - l')) t s x := key wt 1 (fun v => by rw [wt_neg]; grind)
  have z : ∀ l l' : Nat, (l : Rat) + l' = 3 → miss (fun v => xt (v + 1 - l)) (1 - t) s (-x) = -1 * miss (fun v => xt (v + 1 - l')) t s x := key xt (-1) (fun v => by rw [xt_neg]; grind)
  unfold fault
  rw [sum4, sum4, w 0 3 (by rw [c0, c3]; grind), w 1 2 (by rw [c1, c2]; grind), w 2 1 (by rw [c2, c1]; grind), w 3 0 (by rw [c3, c0]; grind),
    z 0 3 (by rw [c0, c3]; grind), z 1 2 (by rw [c1, c2]; grind), z 2 1 (by rw [c2, c1]; grind), z 3 0 (by rw [c3, c0]; grind)]
  simp only [Rat.one_mul, show ∀ y : Rat, -1 * y = -y from fun y => by grind, ab_neg]; grind

/-! ## A row of the table -/

/-- the most that `ω` is for places up to 1 and up to 2 nodes from the middle -/
def omegaMost (R : Nat) : Rat := if R = 1 then 14188 / 10000 else 36315 / 10000

theorem omega_check : Pe.small 256 1 14188 10000 16 8 0 [Pe.x.mul ((((Pe.x.mul .x).sub .one)).mul ((Pe.x.mul .x).sub (.num 4 0 1)))] = true ∧
    Pe.small 8192 1 36315 10000 28 14 0 [Pe.x.mul ((((Pe.x.mul .x).sub .one)).mul ((Pe.x.mul .x).sub (.num 4 0 1)))] = true := by constructor <;> decide +kernel

theorem omega_neg (x : Rat) : ab (omega (-x)) = ab (omega x) := by rw [← ab_neg]; congr 1; unfold omega; grind

theorem omega_le {R : Nat} (hR : R = 1 ∨ R = 2) {x : Rat} (x0 : -(R : Rat) ≤ x) (x1 : x ≤ R) : ab (omega x) ≤ omegaMost R := by
  have e : ∀ y : Rat, Pe.total [Pe.x.mul ((((Pe.x.mul .x).sub .one)).mul ((Pe.x.mul .x).sub (.num 4 0 1)))] y 0 = ab (omega y) + 0 := by
    intro y
    show ab (y * ((y * y - Pe.one.val y 0) * (y * y - (Pe.num 4 0 1).val y 0))) + 0 = _
    rw [Pe.val_one, Pe.val_nat, show ((4 : Nat) : Rat) = 4 from rfl]; unfold omega; congr 2; grind
  have pos : ∀ y : Rat, 0 ≤ y → y ≤ R → ab (omega y) ≤ omegaMost R := by
    intro y y0 y1
    have e1 : ((2 ^ 0 : Nat) : Rat) = 1 := rfl
    rcases hR with h | h
    · subst h
      have c1 : ((1 : Nat) : Rat) = 1 := rfl
      have h := Pe.small_spec omega_check.1 (x := y) (y := 0) y0 (by rw [show ((2 ^ 8 : Nat) : Rat) = 256 from rfl]; show y * 256 ≤ 256; grind) Rat.le_refl (by rw [e1]; grind)
      rw [e] at h
      have : ((14188 : Nat) : Rat) / (10000 : Nat) = omegaMost 1 := by decide +kernel
      rw [this] at h; grind
    · subst h
      have c1 : ((2 : Nat) : Rat) = 2 := rfl
      have h := Pe.small_spec omega_check.2 (x := y) (y := 0) y0 (by rw [show ((2 ^ 14 : Nat) : Rat) = 16384 from rfl]; show y * 8192 ≤ 16384; grind) Rat.le_refl (by rw [e1]; grind)
      rw [e] at h
      have : ((36315 : Nat) : Rat) / (10000 : Nat) = omegaMost 2 := by decide +kernel
      rw [this] at h; grind
  rcases Rat.le_total (a := 0) (b := x) with h | h
  · exact pos x h x1
  · rw [← omega_neg]; exact pos (-x) (by grind) (by grind)

/-- a bin without lattice lines near the nodes -/
def smoothOk (s : Rat) (R p : Nat) (a b : Rat) : Bool :=
  let most := fun e : Rat => s * s * s * s * s * omegaMost R * (12 + ab (e - 15) + ab (e - 15 - 6))
  decide (2 * s ≤ a) && (decide (b + 2 * s ≤ 1) && (decide (most (36 * a - 6 * s * R) ≤ (p : Rat) / 100000) && decide (most (36 * b + 6 * s * R) ≤ (p : Rat) / 100000)))

theorem smooth_spec {s a b : Rat} {R p : Nat} (s0 : 0 ≤ s) (hR : R = 1 ∨ R = 2) (h : smoothOk s R p a b = true) {t x : Rat} (h0 : a ≤ t) (h1 : t ≤ b)
    (x0 : -(R : Rat) ≤ x) (x1 : x ≤ R) : fault t s x ≤ (p : Rat) / 100000 := by
  unfold smoothOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨ha, hb, hl, hh⟩ := h
  have R2 : (R : Rat) ≤ 2 := by rcases hR with h | h <;> subst h <;> decide +kernel
  have o := omega_le hR x0 x1
  have o0 := ab_nonneg (omega x)
  have s5 : 0 ≤ s * s * s * s * s := Rat.mul_nonneg (Rat.mul_nonneg (mul_nonneg3 s0 s0 s0) s0) s0
  rw [gap_smooth s0 (by grind) (by grind) (by grind) (by grind)]
  have m1 := Rat.mul_le_mul_of_nonneg_left x1 s0; have m2 := Rat.mul_le_mul_of_nonneg_left x0 s0
  have c1 := Rat.mul_le_mul_of_nonneg_left o s5
  have c0 := Rat.mul_nonneg s5 (Rat.le_trans o0 o)
  -- the largest one is at an end
  have ends : ∀ {l e h c m : Rat}, 0 ≤ c → l ≤ e → e ≤ h → c * (12 + ab (l - 15) + ab (l - 15 - 6)) ≤ m → c * (12 + ab (h - 15) + ab (h - 15 - 6)) ≤ m →
      c * (12 + ab (e - 15) + ab (e - 15 - 6)) ≤ m := by
    intro l e h c m c0 h1 h2 h3 h4
    have : 12 + ab (e - 15) + ab (e - 15 - 6) ≤ 12 + ab (l - 15) + ab (l - 15 - 6) ∨ 12 + ab (e - 15) + ab (e - 15 - 6) ≤ 12 + ab (h - 15) + ab (h - 15 - 6) := by
      unfold ab; grind
    rcases this with h5 | h5 <;> have := Rat.mul_le_mul_of_nonneg_left h5 c0 <;> grind
  have r := ends (e := 6 * s * x + 36 * t) c0 (by grind) (by grind) hl hh
  have k0 : 0 ≤ 12 + ab (6 * s * x + 36 * t - 15) + ab (6 * s * x + 36 * t - 15 - 6) := by have := ab_nonneg (6 * s * x + 36 * t - 15); have := ab_nonneg (6 * s * x + 36 * t - 15 - 6); grind
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right c1 k0) r

/-- a bin in `n` parts -/
noncomputable def binOk (Q S R p b n : Nat) : Bool :=
  let e := Nat.div Q 1048576
  let C := Nat.sub (Nat.add Q (Nat.mul b (Nat.div Q 64))) e
  let H := Nat.div (Nat.add (Nat.add (Nat.div Q 64) (Nat.mul 2 e)) (Nat.sub n 1)) n
  and (and (Nat.ble 1 n) (and (Nat.ble (Nat.mul 8 S) (Nat.mul 3 Q)) (and (Nat.ble (Nat.mul 3 Q) (Nat.mul 4 C)) (Nat.ble (Nat.mul 4 (Nat.add C (Nat.mul n H))) (Nat.mul 9 Q)))))
    (linesOk Q S H R p C n)

theorem lines_spec {Q S H R p C : Nat} : ∀ {n : Nat}, linesOk Q S H R p C n = true → ∀ i ≤ n, lineOk Q S H R p (C + i * H) = true := by
  intro n
  induction n with
  | zero => intro h i hi; rw [show i = 0 by omega, show C + 0 * H = C by omega]; exact h
  | succ n ih =>
    intro h i hi
    have h : (and (linesOk Q S H R p C n) (lineOk Q S H R p (C + (n + 1) * H))) = true := h
    rw [Bool.and_eq_true] at h
    rcases Nat.lt_or_ge n i with h1 | h1
    · rw [show i = n + 1 by omega]; exact h.2
    · exact ih h.1 i h1

theorem bin_spec {Q' S R p b n : Nat} (hQ : 0 < Q') (hS : 0 < S) (hR : R = 1 ∨ R = 2) (h : binOk (Q' * 1048576) S R p b n = true) {t x : Rat}
    (h0 : (b : Rat) / 64 - 1 / 1048576 ≤ t) (h1 : t ≤ ((b : Rat) + 1) / 64 + 1 / 1048576) (x0 : -(R : Rat) ≤ x) (x1 : x ≤ R) :
    fault t ((S : Rat) / (Q' * 1048576 : Nat)) x ≤ (p : Rat) / 100000 := by
  obtain ⟨Q, hq⟩ : ∃ Q, Q = Q' * 1048576 := ⟨_, rfl⟩
  rw [← hq] at h ⊢
  have e0 : Q / 1048576 = Q' := by omega
  have e1 : Q / 64 = Q' * 16384 := by omega
  have h : (and (and (Nat.ble 1 n) (and (Nat.ble (8 * S) (3 * Q)) (and (Nat.ble (3 * Q) (4 * (Q + b * (Q / 64) - Q / 1048576)))
      (Nat.ble (4 * (Q + b * (Q / 64) - Q / 1048576 + n * ((Q / 64 + 2 * (Q / 1048576) + (n - 1)) / n))) (9 * Q)))))
      (linesOk Q S ((Q / 64 + 2 * (Q / 1048576) + (n - 1)) / n) R p (Q + b * (Q / 64) - Q / 1048576) n)) = true := h
  rw [e0, e1] at h
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨hn, h8, h3, h9⟩, hl⟩ := h
  generalize hC : Q + b * (Q' * 16384) - Q' = C at *
  generalize hH : (Q' * 16384 + 2 * Q' + (n - 1)) / n = H at *
  have Q0 : 0 < Q := by omega
  have q0 : (0 : Rat) < Q := by exact_mod_cast Q0
  have hR' : R ≤ 2 := by omega
  have nH : Q' * 16384 + 2 * Q' ≤ n * H := by
    have := Nat.div_add_mod (Q' * 16384 + 2 * Q' + (n - 1)) n
    have := Nat.mod_lt (Q' * 16384 + 2 * Q' + (n - 1)) (show 0 < n by omega)
    rw [hH] at *; omega
  -- the place in whole numbers
  generalize hV : (Q : Rat) * (t + 1) = V
  have cQ : ((Q : Nat) : Rat) = Q' * 1048576 := by rw [hq]; push_cast; rfl
  have eC : (C : Rat) + Q' = Q + b * (Q' * 16384) := by
    have : C + Q' = Q + b * (Q' * 16384) := by omega
    exact_mod_cast congrArg (fun z : Nat => (z : Rat)) this
  have enH : (Q' : Rat) * 16384 + 2 * Q' ≤ n * H := by
    have : ((Q' * 16384 + 2 * Q' : Nat) : Rat) ≤ (n * H : Nat) := by exact_mod_cast nH
    push_cast at this; exact this
  have m1 := Rat.mul_le_mul_of_nonneg_left h0 (Rat.le_of_lt q0)
  have m2 := Rat.mul_le_mul_of_nonneg_left h1 (Rat.le_of_lt q0)
  have k1 : (Q : Rat) * ((b : Rat) / 64 - 1 / 1048576) = b * (Q' * 16384) - Q' := by rw [cQ]; grind
  have k2 : (Q : Rat) * (((b : Rat) + 1) / 64 + 1 / 1048576) = b * (Q' * 16384) + Q' * 16384 + Q' := by rw [cQ]; grind
  have eV : V = Q * t + Q := by rw [← hV]; grind
  rw [k1] at m1; rw [k2] at m2
  have V0 : (C : Rat) ≤ V := by grind
  have V1 : V ≤ C + n * H := by grind
  -- the part of the bin that it is in
  have part : ∀ k : Nat, 1 ≤ k → V ≤ C + k * H → ∃ i < k, (C : Rat) + i * H ≤ V ∧ V ≤ C + (i + 1) * H := by
    intro k
    induction k with
    | zero => intro h; omega
    | succ k ih =>
      intro _ hk
      have ek : ((k + 1 : Nat) : Rat) = k + 1 := by push_cast; rfl
      rcases Rat.le_total (a := V) (b := (C : Rat) + k * H) with h | h
      · rcases Nat.eq_zero_or_pos k with h2 | h2
        · subst h2; exact ⟨0, by omega, by rw [show ((0 : Nat) : Rat) = 0 from rfl]; grind, by rw [show ((0 : Nat) : Rat) = 0 from rfl] at *; rw [ek] at hk; grind⟩
        · obtain ⟨i, h3, h4⟩ := ih h2 h; exact ⟨i, by omega, h4⟩
      · exact ⟨k, by omega, h, by rw [ek] at hk; exact hk⟩
  obtain ⟨i, hi, i0, i1⟩ := part n hn V1
  have hCi : ∀ k ≤ n, 3 * Q ≤ 4 * (C + k * H) ∧ 4 * (C + k * H) ≤ 9 * Q := by
    intro k hk; have := Nat.mul_le_mul_right H hk; omega
  have q1 : (Q : Rat) * (Q : Rat)⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
  have at' : ∀ k ≤ n, fault (((C + k * H : Nat) : Rat) / Q - 1) ((S : Rat) / Q) x + 244 * bent ((S : Rat) / Q) x * (((H : Rat) / Q) * ((H : Rat) / Q)) / 8 ≤ (p : Rat) / 100000 := by
    intro k hk
    have := hCi k hk
    exact line_spec Q0 hS (by omega) (by omega) hR' (lines_spec hl k hk) (by rw [Rat.div_def]; grind) (by rw [Rat.div_def]; grind) x0 x1
  have a0 := at' i (by omega); have a1 := at' (i + 1) (by omega)
  generalize hr : 244 * bent ((S : Rat) / Q) x * (((H : Rat) / Q) * ((H : Rat) / Q)) / 8 = r at *
  have R2 : (R : Rat) ≤ 2 := by exact_mod_cast hR'
  have qi : (0 : Rat) ≤ (Q : Rat)⁻¹ := Rat.le_of_lt (Rat.inv_pos.2 q0)
  have scale : ∀ {a b : Rat}, a ≤ b → a / Q ≤ b / Q := fun h => by rw [Rat.div_def, Rat.div_def]; exact Rat.mul_le_mul_of_nonneg_right h qi
  have hS' : (8 : Rat) * S ≤ 3 * Q := by exact_mod_cast h8
  have ci0 := hCi i (by omega); have ci1 := hCi (i + 1) (by omega)
  have ci0' : (3 : Rat) * Q ≤ 4 * (C + i * H : Nat) := by exact_mod_cast ci0.1
  have ci1' : (4 : Rat) * (C + (i + 1) * H : Nat) ≤ 9 * Q := by exact_mod_cast ci1.2
  have et : t = V / Q - 1 := by rw [← hV, Rat.div_def]; grind
  have b0 : ((C + i * H : Nat) : Rat) ≤ V := by push_cast; exact i0
  have b1 : V ≤ ((C + (i + 1) * H : Nat) : Rat) := by push_cast; exact i1
  have g := gap_between (a := ((C + i * H : Nat) : Rat) / Q - 1) (b := ((C + (i + 1) * H : Nat) : Rat) / Q - 1) (s := (S : Rat) / Q) (x := x) (m := (p : Rat) / 100000 - r) (t := t)
    (by have := scale ci0'; rw [Rat.div_def, Rat.div_def] at this; rw [Rat.div_def]; grind) (by have := scale ci1'; rw [Rat.div_def, Rat.div_def] at this; rw [Rat.div_def]; grind)
    (by rw [Rat.div_def]; exact Rat.mul_nonneg (by exact_mod_cast Nat.zero_le S) qi) (by have := scale hS'; rw [Rat.div_def, Rat.div_def] at this; rw [Rat.div_def]; grind)
    (by grind) (by grind) (by grind) (by grind) (by rw [et]; have := scale b0; grind) (by rw [et]; have := scale b1; grind)
  have eH : ((C + (i + 1) * H : Nat) : Rat) / Q - 1 - (((C + i * H : Nat) : Rat) / Q - 1) = (H : Rat) / Q := by push_cast; rw [Rat.div_def, Rat.div_def, Rat.div_def]; grind
  rw [eH, hr] at g; grind

/-- the row `p` of the table, for nodes `S / Q` apart. `n` has the number of parts for each bin, 0 if there is no lattice line near the nodes -/
noncomputable def rowOk (Q S R : Nat) (p n : List Nat) : Bool :=
  (List.range 32).all fun b => cond (Nat.beq (n.getD b 0) 0) (smoothOk ((S : Rat) / Q) R (p.getD b 0) ((b : Rat) / 64 - 1 / 1048576) (((b : Rat) + 1) / 64 + 1 / 1048576))
    (binOk Q S R (p.getD b 0) b (n.getD b 0))

/-- which bin the C code takes for a number from 0 to 63, or something over that -/
def foldBin (k : Nat) : Nat := if k < 32 then k else if k < 64 then 63 - k else 0

/-- **What a row of the table says**, for the middle node anywhere in a lattice cell, and a bit outside -/
theorem row_spec {Q' S R : Nat} {p n : List Nat} (hQ : 0 < Q') (hS : 0 < S) (hR : R = 1 ∨ R = 2) (h : rowOk (Q' * 1048576) S R p n = true) {k : Nat} (hk : k ≤ 64) {t x : Rat}
    (h0 : (k : Rat) / 64 - 1 / 1048576 ≤ t) (h1 : t ≤ ((k : Rat) + 1) / 64 + 1 / 1048576) (h2 : t ≤ 1 + 1 / 1048576) (x0 : -(R : Rat) ≤ x) (x1 : x ≤ R) :
    fault t ((S : Rat) / (Q' * 1048576 : Nat)) x ≤ ((p.getD (foldBin k) 0 : Nat) : Rat) / 100000 := by
  have half : ∀ b : Nat, b < 32 → ∀ t x : Rat, (b : Rat) / 64 - 1 / 1048576 ≤ t → t ≤ ((b : Rat) + 1) / 64 + 1 / 1048576 → -(R : Rat) ≤ x → x ≤ R →
      fault t ((S : Rat) / (Q' * 1048576 : Nat)) x ≤ ((p.getD b 0 : Nat) : Rat) / 100000 := by
    intro b hb t x h0 h1 x0 x1
    have hb := List.all_eq_true.1 h b (List.mem_range.2 hb)
    cases hn : Nat.beq (n.getD b 0) 0 with
    | true =>
      rw [hn, Bool.cond_true] at hb
      exact smooth_spec (by rw [Rat.div_def]; exact Rat.mul_nonneg (by exact_mod_cast Nat.zero_le S) (Rat.le_of_lt (Rat.inv_pos.2 (by exact_mod_cast (by omega : 0 < Q' * 1048576))))) hR hb h0 h1 x0 x1
    | false => rw [hn, Bool.cond_false] at hb; exact bin_spec hQ hS hR hb h0 h1 x0 x1
  unfold foldBin
  split
  · rename_i hk; exact half k hk t x h0 h1 x0 x1
  · rename_i hk1
    rw [← gap_turn]
    split
    · rename_i hk2
      have e : ((63 - k : Nat) : Rat) + k = 63 := by exact_mod_cast (by omega : 63 - k + k = 63)
      exact half _ (by omega) _ _ (by grind) (by grind) (by grind) (by grind)
    · have e : (k : Rat) = 64 := by exact_mod_cast (by omega : k = 64)
      rw [e] at h0
      exact half 0 (by omega) _ _ (by rw [show ((0 : Nat) : Rat) = 0 from rfl]; grind) (by rw [show ((0 : Nat) : Rat) = 0 from rfl]; grind) (by grind) (by grind)

end MeasureProof
