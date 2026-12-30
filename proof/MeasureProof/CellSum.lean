import MeasureProof.Shift

/-! # The octaves at the cells

`octaveAt` is one octave for one cell in `add_cells`. The code finds the lattice points around all cells of a block that it needs, from the lowest
place on. `octave_ours` says how exact the result is, and `val_off` the same for a sum of octaves, in any order. -/

namespace MeasureProof

section
variable {m : Type → Type} [Monad m] (A : Arith m)

/-- the place on the lattice in one direction: the lattice point before it, and the distance from there. `x0` is the middle of the block, `lo` the lowest
`tu` of the cells and `tu` the one of this cell. The first of the block's lattice points is `gx` in C -/
def onLattice (f4 x0 lo tu : Rat) : m (Int × Rat) := do
  let g ← A.add2 (← A.mul2 lo f4) (← A.sub2 x0 (1 / 1000))
  let fx ← A.float (← A.sub2 x0 g.floor)
  let x ← A.add fx (← A.mul tu f4)
  return (g.floor + trunc x, ← A.frac x (trunc x))

/-- the middle of block `b` -/
def middle (start f origin : Rat) (b : Nat) : m Rat := do
  A.add2 (← A.add2 (← A.mul2 (start + 7 / 2) f) origin) (← A.mul2 b (8 * f))

/-- one octave in `add_cells` -/
def octaveAt (amp f : Rat) (p : Perlin) (startx startz : Rat) (bx bz : Nat) (lou lov tu tv : Rat) : m Rat := do
  let f4 ← A.float (4 * f)
  let x ← onLattice A f4 (← middle A startx f p.a bx) lou tu
  let z ← onLattice A f4 (← middle A startz f p.c bz) lov tv
  cellOf A (← nodes A amp p.b p.field x.1 z.1) x.2 z.2
end

/-! ## Places -/

theorem middle_off {start f origin x b : Rat} {i : Nat} (hf : 0 ≤ f) (f1 : f ≤ 1) (hi : i < 8) (hs : ab start + 64 ≤ b) (hb : b ≤ 1000000000) (ho : 0 ≤ origin ∧ origin ≤ 256)
    (h : middle all start f origin i x) : ab (x - (f * (start + 7 / 2 + 8 * i) + origin)) ≤ splitOff f b ∧ ab x ≤ b * f + 260 := by
  obtain ⟨p, h1, x0, h2, q, h3, h4⟩ := h
  have i0 : (0 : Rat) ≤ i := by exact_mod_cast Nat.zero_le i
  have i1 : (i : Rat) ≤ 7 := by exact_mod_cast (by omega : i ≤ 7)
  have S := ab_nonneg start
  have a0 : ab (start + 7 / 2) ≤ ab start + 7 / 2 := by have := ab_add start (7 / 2); rw [ab_of_nonneg (show (0 : Rat) ≤ 7 / 2 by decide +kernel)] at this; exact this
  have a1 : ab ((start + 7 / 2) * f) ≤ (ab start + 7 / 2) * f := by rw [ab_mul, ab_of_nonneg hf]; exact Rat.mul_le_mul_of_nonneg_right a0 hf
  have e1 := near2 h1.1 a1
  have a2 : ab (i * (8 * f)) ≤ 56 * f := by
    have := Rat.mul_le_mul_of_nonneg_right i1 (show 0 ≤ 8 * f by grind)
    rw [ab_of_nonneg (Rat.mul_nonneg i0 (by grind))]; grind
  have e2 := near2 h3.1 a2
  have bf := Rat.mul_le_mul_of_nonneg_right hs hf
  have sf := Rat.mul_nonneg S hf
  have bf1 : b * f ≤ 1000000000 := by have := mul_le (show 0 ≤ b by grind) (show (0 : Rat) ≤ 1 by decide +kernel) hb f1; grind
  have U := u2_pos
  have t1 : ((ab start + 7 / 2) * f + 1) * u2 ≤ 1 / 10 := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (show _ ≤ (2000000000 : Rat) by grind) (Rat.le_of_lt U)) (by decide +kernel)
  have t2 : (56 * f + 1) * u2 ≤ 1 / 10 := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (show _ ≤ (64 : Rat) by grind) (Rat.le_of_lt U)) (by decide +kernel)
  have o1 : ab origin ≤ 256 := by rw [ab_of_nonneg ho.1]; exact ho.2
  have b1 : ab (p + origin) ≤ (ab start + 7 / 2) * f + 257 := by
    have := ab_add ((start + 7 / 2) * f) (p - (start + 7 / 2) * f); rw [show (start + 7 / 2) * f + (p - (start + 7 / 2) * f) = p by grind] at this
    have := ab_add p origin; grind
  have e3 := near2 h2.1 b1
  have t3 : ((ab start + 7 / 2) * f + 257 + 1) * u2 ≤ 1 / 10 := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (show _ ≤ (2000000000 : Rat) by grind) (Rat.le_of_lt U)) (by decide +kernel)
  have b2 : ab (x0 + q) ≤ (ab start + 7 / 2) * f + 56 * f + 258 := by
    have := ab_add (p + origin) (x0 - (p + origin)); rw [show p + origin + (x0 - (p + origin)) = x0 by grind] at this
    have := ab_add (i * (8 * f)) (q - i * (8 * f)); rw [show i * (8 * f) + (q - i * (8 * f)) = q by grind] at this
    have := ab_add x0 q; grind
  have e4 := near2 h4.1 b2
  have v1 := ab_via x (x0 + q) (f * (start + 7 / 2 + 8 * i) + origin)
  have v2 := ab_add (x0 - (p + origin)) (p - (start + 7 / 2) * f + (q - i * (8 * f))); have v3 := ab_add (p - (start + 7 / 2) * f) (q - i * (8 * f))
  rw [show x0 - (p + origin) + (p - (start + 7 / 2) * f + (q - i * (8 * f))) = x0 + q - (f * (start + 7 / 2 + 8 * i) + origin) by grind] at v2
  have fin : ((ab start + 7 / 2) * f + 1) * u2 + (56 * f + 1) * u2 + ((ab start + 7 / 2) * f + 257 + 1) * u2 + ((ab start + 7 / 2) * f + 56 * f + 258 + 1) * u2 ≤ splitOff f b := by
    unfold splitOff
    rw [← Rat.add_mul, ← Rat.add_mul, ← Rat.add_mul]
    exact Rat.mul_le_mul_of_nonneg_right (by grind) (Rat.le_of_lt U)
  refine ⟨by grind, ?_⟩
  have t4 : ((ab start + 7 / 2) * f + 56 * f + 258 + 1) * u2 ≤ 1 := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (show _ ≤ (2000000000 : Rat) by grind) (Rat.le_of_lt U)) (by decide +kernel)
  have := ab_add (x0 + q) (x - (x0 + q)); rw [show x0 + q + (x - (x0 + q)) = x by grind] at this
  grind

/-- the four roundings of a place: `y` is the one of the block without them, `t` what is added for the cell and `W` the most of that -/
theorem along_mid {y c fx t p x W : Rat} (e5 : ab (c - y) ≤ 1 / 1000 * u) (e6 : ab (fx - c) ≤ u * (W + 1003 / 1000) + speck) (e7 : ab (p - t) ≤ u * W + speck)
    (e8 : ab (x - (fx + p)) ≤ u * (2 * W + 1004 / 1000) + speck) : ab (x - (y + t)) ≤ (4 * W + 2009 / 1000) * u + 3 * speck := by
  have q1 := ab_via x (fx + p) (y + t)
  have q2 := ab_add (fx - c + (c - y)) (p - t); have q3 := ab_add (fx - c) (c - y)
  rw [show fx - c + (c - y) + (p - t) = fx + p - (y + t) by grind] at q2
  have : u * (W + 1003 / 1000) + speck + (1 / 1000 * u) + (u * W + speck) + (u * (2 * W + 1004 / 1000) + speck) ≤ (4 * W + 2009 / 1000) * u + 3 * speck := by
    have := u_pos; generalize u = v at *; generalize speck = z; grind
  generalize (4 * W + 2009 / 1000) * u + 3 * speck = R at *; generalize u * (W + 1003 / 1000) + speck = A at *; generalize u * W + speck = B at *
  generalize u * (2 * W + 1004 / 1000) + speck = C at *; generalize 1 / 1000 * u = E at *
  grind

/-- how far a place in `add_cells` is off: `f` is the frequency, `U` the most and `e` the error of `tu` and `tv`, and `D` the error of the middle of the block -/
def alongOff (f U e D : Rat) : Rat := D + 4 * f * e + (20 * (f * U) + 21 / 10) * u + 20 * speck

theorem along_off {f f4 x0 X lo tu T U e D : Rat} {r : Int × Rat} (hf : 0 ≤ f) (f1 : f ≤ 1) (h4 : ab (f4 - 4 * f) ≤ u * (4 * f) + speck) (f40 : 0 ≤ f4) (hx : ab (x0 - X) ≤ D) (hx1 : ab x0 ≤ 1000000000)
    (hlo : lo ≤ tu) (hl : ab lo ≤ U) (ht : ab tu ≤ U) (hT : ab (tu - T) ≤ e) (U1 : U ≤ 10) (h : onLattice all f4 x0 lo tu r) :
    0 ≤ r.2 ∧ r.2 ≤ 1 ∧ ab (r.1 + r.2 - (X + 4 * f * T)) ≤ alongOff f U e D := by
  obtain ⟨a, h1, b, h2, g, h3, c, h5, fx, h6, p, h7, x, h8, dx, h9, rfl⟩ := h
  have U0 := Rat.le_trans (ab_nonneg _) hl
  have k1 : u * (4 * f) + speck ≤ 1 / 1000 := by
    have := Rat.mul_le_mul_of_nonneg_left (show 4 * f ≤ 4 by grind) (Rat.le_of_lt u_pos)
    exact Rat.le_trans (show _ ≤ u * 4 + speck by grind) (by decide +kernel)
  have f4b : f4 ≤ 4 * f + (u * (4 * f) + speck) := by rw [ab_le] at h4; grind
  have f41 : f4 ≤ 41 / 10 := by grind
  have uf : U * f4 ≤ 41 := by have := mul_le U0 (show (0 : Rat) ≤ 41 / 10 by decide +kernel) U1 f41; grind
  have uf0 := Rat.mul_nonneg U0 f40
  have prod : ∀ {t : Rat}, ab t ≤ U → ab (t * f4) ≤ U * f4 := fun h => by rw [ab_mul, ab_of_nonneg f40]; exact Rat.mul_le_mul_of_nonneg_right h f40
  have e1 := near2 h1.1 (prod hl)
  have e2 := near2 h2 (b := 1000000001) (by have := ab_sub x0 (1 / 1000); have : ab (1 / 1000 : Rat) ≤ 1 := by decide +kernel
                                            grind)
  have t1 : (U * f4 + 1) * u2 ≤ 1 / 100000000 := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (show _ ≤ (42 : Rat) by grind) (Rat.le_of_lt u2_pos)) (by decide +kernel)
  have t2 : (1000000001 + 1) * u2 ≤ 2 / 10000000 := by decide +kernel
  have e3 := near2 h3.1 (b := 1000000100) (by
    have := ab_add (lo * f4) (a - lo * f4); rw [show lo * f4 + (a - lo * f4) = a by grind] at this
    have := ab_add (x0 - 1 / 1000) (b - (x0 - 1 / 1000)); rw [show x0 - 1 / 1000 + (b - (x0 - 1 / 1000)) = b by grind] at this
    have := prod hl; have := ab_sub x0 (1 / 1000); have : ab (1 / 1000 : Rat) ≤ 1 := by decide +kernel
    have := ab_add a b; grind)
  have t3 : (1000000100 + 1) * u2 ≤ 2 / 10000000 := by decide +kernel
  have fl := floor_spec g
  -- where the first lattice point is
  have pl := ab_le.1 (prod hl); have pt := prod ht
  have g1 : ab (g - (lo * f4 + x0 - 1 / 1000)) ≤ 1 / 1000000 := by
    have := ab_via g (a + b) (lo * f4 + x0 - 1 / 1000); have := ab_add (a - lo * f4) (b - (x0 - 1 / 1000))
    rw [show a - lo * f4 + (b - (x0 - 1 / 1000)) = a + b - (lo * f4 + x0 - 1 / 1000) by grind] at this; grind
  rw [ab_le] at g1
  have y1 : ab (x0 - g.floor) ≤ U * f4 + 1002 / 1000 := by rw [ab_le]; constructor <;> grind
  have low : 999 / 1000000 ≤ x0 - g.floor + tu * f4 := by
    have := Rat.mul_le_mul_of_nonneg_right hlo f40; grind
  have e5 := near2 h5 y1
  have t5 : (U * f4 + 1002 / 1000 + 1) * u2 ≤ 1 / 1000 * u := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (show _ ≤ (44 : Rat) by grind) (Rat.le_of_lt u2_pos)) (by decide +kernel)
  have su : 1 / 1000 * u ≤ 1 / 100000 := by decide +kernel
  have c1 : ab c ≤ U * f4 + 1003 / 1000 := by
    have := ab_add (x0 - g.floor) (c - (x0 - g.floor)); rw [show x0 - g.floor + (c - (x0 - g.floor)) = c by grind] at this; grind
  have e6 := h6.1.part (by grind)
  have e7 := near_of_exact h7 (by grind)
  have m6 := Rat.mul_le_mul_of_nonneg_left c1 (Rat.le_of_lt u_pos); have m7 := Rat.mul_le_mul_of_nonneg_left pt (Rat.le_of_lt u_pos)
  have b6 : u * (U * f4 + 1003 / 1000) + speck ≤ 1 / 100000 := by
    have := Rat.mul_le_mul_of_nonneg_left (show U * f4 + 1003 / 1000 ≤ 43 by grind) (Rat.le_of_lt u_pos)
    exact Rat.le_trans (show _ ≤ u * 43 + speck by grind) (by decide +kernel)
  have sm : ab (fx + p) ≤ 2 * (U * f4) + 1004 / 1000 := by
    have := ab_add c (fx - c); rw [show c + (fx - c) = fx by grind] at this
    have := ab_add (tu * f4) (p - tu * f4); rw [show tu * f4 + (p - tu * f4) = p by grind] at this
    have b7 : u * (U * f4) + speck ≤ 1 / 100000 := by have := u_pos; grind
    have := ab_add fx p; grind
  have e8 := h8.near.part (by grind)
  have m8 := Rat.mul_le_mul_of_nonneg_left sm (Rat.le_of_lt u_pos)
  have r6 : ab (fx - c) ≤ u * (U * f4 + 1003 / 1000) + speck := Rat.le_trans e6 (add_le m6 Rat.le_refl)
  have r7 : ab (p - tu * f4) ≤ u * (U * f4) + speck := Rat.le_trans e7 (add_le m7 Rat.le_refl)
  have r8 : ab (x - (fx + p)) ≤ u * (2 * (U * f4) + 1004 / 1000) + speck := Rat.le_trans e8 (add_le m8 Rat.le_refl)
  have mid := along_mid (Rat.le_trans e5 t5) r6 r7 r8
  clear e5 e6 e7 e8 t5 r6 r7 r8 m6 m7 m8 sm b6 c1 h1 h2 h3 h5 h6 h7 h8 e1 e2 e3 t1 t2 t3 su
  have small : (4 * (U * f4) + 2009 / 1000) * u + 3 * speck ≤ 1 / 10000 := by
    have := Rat.mul_le_mul_of_nonneg_right (show 4 * (U * f4) + 2009 / 1000 ≤ 167 by grind) (Rat.le_of_lt u_pos)
    exact Rat.le_trans (show _ ≤ 167 * u + 3 * speck by grind) (by decide +kernel)
  have xp : 0 ≤ x := by have := ab_le.1 mid; grind
  have tr : trunc x = x.floor := by unfold trunc; exact ite_eq_left xp
  dsimp only
  rw [tr] at h9 ⊢
  have fr := frac_le x
  have e9 : dx = x - x.floor := h9
  refine ⟨by rw [e9]; exact fr.1, by rw [e9]; exact fr.2, ?_⟩
  -- everything together
  have s1 : ab (tu * f4 - 4 * f * T) ≤ U * (u * (4 * f) + speck) + 4 * f * e := by
    have := ab_mul_le ht h4
    have a2 : ab (4 * f * (tu - T)) ≤ 4 * f * e := by rw [ab_mul_nonneg (show 0 ≤ 4 * f by grind)]; exact Rat.mul_le_mul_of_nonneg_left hT (by grind)
    have := ab_add (tu * (f4 - 4 * f)) (4 * f * (tu - T))
    rw [show tu * (f4 - 4 * f) + 4 * f * (tu - T) = tu * f4 - 4 * f * T by grind] at this; grind
  have s3 := ab_add (x - (x0 - g.floor + tu * f4)) (x0 - X)
  have s4 := ab_add (x - (x0 - g.floor + tu * f4) + (x0 - X)) (tu * f4 - 4 * f * T)
  rw [show x - (x0 - g.floor + tu * f4) + (x0 - X) + (tu * f4 - 4 * f * T) = ((g.floor + x.floor : Int) : Rat) + dx - (X + 4 * f * T) by rw [e9]; push_cast; grind] at s4
  refine Rat.le_trans s4 ?_
  have w1 : U * f4 ≤ 4 * (f * U) + 1 / 100 := by
    have := Rat.mul_le_mul_of_nonneg_left f4b U0; have := mul_le U0 (show (0 : Rat) ≤ 1 / 1000 by decide +kernel) U1 k1; grind
  have w2 := Rat.mul_le_mul_of_nonneg_right w1 (Rat.le_of_lt u_pos)
  have w3 := Rat.mul_le_mul_of_nonneg_right U1 (show 0 ≤ speck by decide +kernel)
  have w4 : 0 ≤ speck := by decide +kernel
  have w5 : (4 * (U * f4) + 2009 / 1000) * u + 3 * speck + U * (u * (4 * f) + speck) ≤ (20 * (f * U) + 21 / 10) * u + 20 * speck := by
    have := u_pos; generalize speck = z at *; generalize u = v at *; grind
  unfold alongOff
  generalize (4 * (U * f4) + 2009 / 1000) * u + 3 * speck = R1 at *; generalize U * (u * (4 * f) + speck) = R2 at *
  generalize (20 * (f * U) + 21 / 10) * u = R3 at *; generalize 4 * f * e = R4 at *; generalize 20 * speck = R5 at *
  grind

/-! ## An octave -/

/-- the error of an octave of amplitude 1 at a cell. `blockEst` is for the place in the block -/
def cellOff (k : Consts) (f : Rat) : Rat := cellMost * u + 13 / 2 * alongOff f ((blockEst k).m + (blockEst k).e) (blockEst k).e (splitOff f reach) + 17 / 2 * (2 * u2)

/-- what the cells and the blocks are: cell `i` of block `b` in tile `t`, in one direction -/
theorem cell_place (f origin S : Rat) (t : Int) (b i : Nat) :
    f * (tile0 t + 7 / 2 + 8 * b) + origin + 4 * f * ((i - 7 / 2 + S) / 4) = f * (((64 * t + (8 * b + i : Nat) : Int) : Rat) + S) + origin := by
  unfold tile0; push_cast; grind

/-- a place in its block that `inBlock` can give, and the lowest one of the cells that are done together -/
structure Placed (k : Consts) (i : Nat) (S lo t : Rat) : Prop where
  off : (blockEst k).Of t ((i - 7 / 2 + S) / 4)
  low : lo ≤ t
  most : ab lo ≤ (blockEst k).m + (blockEst k).e

theorem octave_ours {k : Consts} {amp f : Rat} {p : Perlin} (hp : p.Ok) (hs : Scale amp) (hf : 0 ≤ f) (f1 : f ≤ 1) (hk : (blockEst k).m + (blockEst k).e ≤ 10) {tx tz : Int} (hx : Close tx) (hz : Close tz)
    {bx bz i j : Nat} (hbx : bx < 8) (hbz : bz < 8) {S S' lou lov tu tv r : Rat} (pu : Placed k i S lou tu) (pv : Placed k j S' lov tv)
    (h : octaveAt all amp f p (tile0 tx) (tile0 tz) bx bz lou lov tu tv r) :
    ab (r - amp * p.exact f (((64 * tx + (8 * bx + i : Nat) : Int) : Rat) + S) (((64 * tz + (8 * bz + j : Nat) : Int) : Rat) + S')) ≤ amp * cellOff k f := by
  obtain ⟨f4, h1, x0, h2, x, h3, z0, h4, z, h5, n, h6, h7⟩ := h
  have rb : reach ≤ 1000000000 := by decide +kernel
  have mx := middle_off hf f1 hbx hx rb hp.a h2; have mz := middle_off hf f1 hbz hz rb hp.c h4
  have f40 : 0 ≤ f4 := h1.2.1 (by grind)
  have a4 : ab (4 * f) = 4 * f := ab_of_nonneg (by grind)
  have e4 := h1.1.part (by rw [a4]; grind)
  rw [a4] at e4
  have big : reach * f + 260 ≤ 1000000000 := by
    have := Rat.mul_le_mul_of_nonneg_left f1 (show 0 ≤ reach by decide +kernel); have : reach * 1 + 260 ≤ 1000000000 := by decide +kernel
    grind
  have X := along_off hf f1 e4 f40 mx.1 (Rat.le_trans mx.2 big) pu.low pu.most pu.off.abs pu.off.off hk h3
  have Z := along_off hf f1 e4 f40 mz.1 (Rat.le_trans mz.2 big) pv.low pv.most pv.off.abs pv.off.off hk h5
  rw [cell_place] at X Z
  obtain ⟨d, d0, d1, hd, hn⟩ := nodes_off hs p.field_two h6
  have c := cells_off hs d0 d1 (corners_two p.field_two x.1 p.b.floor z.1) hn X.1 X.2.1 Z.1 Z.2.1 h7
  have q := place_off p.field_two X.1 X.2.1 d0 d1 Z.1 Z.2.1 X.2.2 Z.2.2 hd
  have v := ab_via (r / amp) (noise (corners p.field x.1 p.b.floor z.1) x.2 d z.2) (p.exact f (((64 * tx + (8 * bx + i : Nat) : Int) : Rat) + S) (((64 * tz + (8 * bz + j : Nat) : Int) : Rat) + S'))
  have s0 := hs.pos
  have e1 : amp * (r / amp) = r := by rw [Rat.mul_comm]; exact Rat.div_mul_cancel (by grind)
  generalize hE : p.exact f (((64 * tx + (8 * bx + i : Nat) : Int) : Rat) + S) (((64 * tz + (8 * bz + j : Nat) : Int) : Rat) + S') = E at *
  have q' : ab (noise (corners p.field x.1 p.b.floor z.1) x.2 d z.2 - E) ≤ 13 / 2 * alongOff f ((blockEst k).m + (blockEst k).e) (blockEst k).e (splitOff f reach) + 17 / 2 * (2 * u2) := by
    rw [← hE]; exact q
  rw [show r - amp * E = amp * (r / amp - E) by grind, ab_mul_nonneg (Rat.le_of_lt s0)]
  refine Rat.mul_le_mul_of_nonneg_left (Rat.le_trans v (Rat.le_trans (add_le c q') ?_)) (Rat.le_of_lt s0)
  unfold cellOff
  rw [Rat.add_assoc]; exact Rat.le_refl

/-! ## Sums in any order -/

/-- the sum over a list -/
def lsum (f : Nat → Rat) : List Nat → Rat
  | [] => 0
  | i :: l => lsum f l + f i

theorem lsum_perm {f : Nat → Rat} {l l' : List Nat} (h : l.Perm l') : lsum f l = lsum f l' := by
  induction h with
  | nil => rfl
  | cons a _ ih => unfold lsum; rw [ih]
  | swap a b l => unfold lsum lsum; grind
  | trans _ _ ih1 ih2 => rw [ih1, ih2]

theorem lsum_append (f : Nat → Rat) (l l' : List Nat) : lsum f (l ++ l') = lsum f l + lsum f l' := by
  induction l with
  | nil => show _ = 0 + _; rw [Rat.zero_add]; rfl
  | cons a l ih => show lsum f (l ++ l') + f a = lsum f l + f a + lsum f l'; rw [ih]; grind

theorem lsum_nonneg {f : Nat → Rat} {l : List Nat} (h : ∀ i ∈ l, 0 ≤ f i) : 0 ≤ lsum f l := by
  induction l with
  | nil => exact Rat.le_refl
  | cons a l ih => exact Rat.add_nonneg (ih fun i hi => h i (List.mem_cons_of_mem _ hi)) (h a List.mem_cons_self)

theorem lsum_le {f g : Nat → Rat} {l : List Nat} (h : ∀ i ∈ l, f i ≤ g i) : lsum f l ≤ lsum g l := by
  induction l with
  | nil => exact Rat.le_refl
  | cons a l ih => exact add_le (ih fun i hi => h i (List.mem_cons_of_mem _ hi)) (h a List.mem_cons_self)

theorem ab_lsum (f : Nat → Rat) (l : List Nat) : ab (lsum f l) ≤ lsum (fun i => ab (f i)) l := by
  induction l with
  | nil => show ab 0 ≤ 0; decide +kernel
  | cons a l ih => exact Rat.le_trans (ab_add _ _) (add_le ih Rat.le_refl)

/-- the octaves from `a` up to `b` -/
def octaves (a b : Nat) : List Nat := List.range' a (b - a)

theorem lsum_all (f : Nat → Rat) (n : Nat) : lsum f (octaves 0 n) = sum n f := by
  unfold octaves
  rw [Nat.sub_zero]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_1_concat, lsum_append, ih, Nat.zero_add]
    show sum n f + (0 + f n) = sum n f + f n
    rw [Rat.zero_add]

theorem lsum_split (f : Nat → Rat) {a b c : Nat} (h1 : a ≤ b) (h2 : b ≤ c) : lsum f (octaves a c) = lsum f (octaves a b) + lsum f (octaves b c) := by
  unfold octaves
  rw [← lsum_append, show c - a = (b - a) + (c - b) by omega, ← List.range'_append_1, show a + (b - a) = b by omega]

/-- adds what `t` gives for each number in the list, the last one first -/
def sumOver {m : Type → Type} [Monad m] (A : Arith m) (t : Nat → m Rat) : List Nat → m Rat
  | [] => pure 0
  | i :: l => do A.add (← sumOver A t l) (← t i)

/-- how far such a sum is off, when no sum is over `T` -/
def sumOff (T : Rat) (e : Nat → Rat) (l : List Nat) : Rat := lsum e l + l.length * roundOff T

theorem sumOff_perm {T : Rat} {e : Nat → Rat} {l l' : List Nat} (h : l.Perm l') : sumOff T e l = sumOff T e l' := by unfold sumOff; rw [lsum_perm h, h.length_eq]

/-- **A sum of numbers, in any order** -/
theorem sumOver_off {t : Nat → Can Rat} {X mm e : Nat → Rat} {T : Rat} (T1 : T ≤ 1048576) (T0 : 0 ≤ T) : ∀ {l : List Nat} {r : Rat}, (∀ i ∈ l, ∀ v, t i v → ab (v - X i) ≤ e i) → (∀ i ∈ l, ab (X i) ≤ mm i) →
    (∀ i ∈ l, 0 ≤ e i) → lsum mm l + sumOff T e l ≤ T → sumOver all t l r → ab (r - lsum X l) ≤ sumOff T e l
  | [], r, _, _, _, _, h => by
    cases h; show ab (0 - 0) ≤ 0 + ((0 : Nat) : Rat) * roundOff T
    rw [show ((0 : Nat) : Rat) = 0 from rfl, Rat.zero_mul]; decide +kernel
  | i :: l, r, ht, hX, he, hT, ⟨s, h1, v, h2, h3⟩ => by
    have R := roundOff_pos T0
    have len : (((i :: l).length : Nat) : Rat) = (l.length : Rat) + 1 := by rw [List.length_cons]; push_cast; rfl
    have so : sumOff T e (i :: l) = sumOff T e l + e i + roundOff T := by unfold sumOff; rw [len]; show lsum e l + e i + _ = _; grind
    have mo : lsum mm (i :: l) = lsum mm l + mm i := rfl
    have xo : lsum X (i :: l) = lsum X l + X i := rfl
    have e0 := he i List.mem_cons_self
    have x1 := hX i List.mem_cons_self
    have m0 := Rat.le_trans (ab_nonneg _) x1
    have v1 := ht i List.mem_cons_self v h2
    have hT' : lsum mm l + sumOff T e l ≤ T := by grind
    have ih := sumOver_off T1 T0 (fun i hi => ht i (List.mem_cons_of_mem _ hi)) (fun i hi => hX i (List.mem_cons_of_mem _ hi)) (fun i hi => he i (List.mem_cons_of_mem _ hi)) hT' h1
    have b1 := Rat.le_trans (ab_lsum X l) (lsum_le fun i hi => hX i (List.mem_cons_of_mem _ hi))
    have b2 := ab_add (lsum X l) (s - lsum X l); rw [show lsum X l + (s - lsum X l) = s by grind] at b2
    have b3 := ab_add (X i) (v - X i); rw [show X i + (v - X i) = v by grind] at b3
    have b4 := ab_add s v
    have c1 := h3.near.part (by grind)
    have c2 := Rat.mul_le_mul_of_nonneg_left (show ab (s + v) ≤ T by grind) (Rat.le_of_lt u_pos)
    have c3 := ab_via r (s + v) (lsum X l + X i); have c4 := ab_add (s - lsum X l) (v - X i)
    rw [show s - lsum X l + (v - X i) = s + v - (lsum X l + X i) by grind] at c4
    have sp : 0 ≤ speck := by decide +kernel
    have c5 : u * ab (s + v) + speck ≤ roundOff T := by unfold roundOff; grind
    rw [so, xo]; grind

end MeasureProof
