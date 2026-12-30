import MeasureProof.CellSum
import MeasureProof.Fit

/-! # The nodes of a block

`nodeSum` is what `fit_nodes` has for one node: the sum of some octaves there. `node_sum_off` says how exact it is. Node `i` of a tile is `h i` cells from the
first one, so that every block has the node in its middle as number 2 of its 5. -/

namespace MeasureProof

section
variable {m : Type → Type} [Monad m] (A : Arith m)

/-- the place of node `i` on the lattice, `start` is the one of the first node in cells -/
def nodeAt (start h f origin : Rat) (i : Nat) : m Rat := do
  let x0 ← A.add2 (← A.mul2 start f) origin
  A.add2 x0 (← A.mul2 i (h * f))

/-- an octave at a node -/
def nodeOctave (amp f h : Rat) (p : Perlin) (startx startz : Rat) (i j : Nat) : m Rat := do
  let x ← nodeAt A startx h f p.a i
  let z ← nodeAt A startz h f p.c j
  let r ← products A amp p.b p.field x z
  A.add (← A.add (← A.add r.1 r.2.1) r.2.2.1) r.2.2.2
end

/-- the first node of a tile, in cells -/
def nodeStart (t : Int) (h : Nat) : Rat := tile0 t + 7 / 2 - 2 * h

/-- the middle of block `b` on the lattice, without rounding -/
def mid0 (f origin : Rat) (t : Int) (b : Nat) : Rat := f * (tile0 t + 7 / 2 + 8 * b) + origin

/-- node `k` of the 5 of block `b` -/
def nodeOf (h b k : Nat) : Nat := 8 / h * b + k

theorem node_place {h : Nat} (hh : h = 4 ∨ h = 8) (f origin : Rat) (t : Int) (b k : Nat) : f * (nodeStart t h + h * (nodeOf h b k : Nat)) + origin = mid0 f origin t b + f * h * ((k : Rat) - 2) := by
  unfold nodeStart mid0 nodeOf
  rcases hh with rfl | rfl
  · rw [show 8 / 4 = 2 from rfl, show ((4 : Nat) : Rat) = 4 from rfl]; push_cast; grind
  · rw [show 8 / 8 = 1 from rfl, show ((8 : Nat) : Rat) = 8 from rfl]; push_cast; grind

theorem node_where {h : Nat} (hh : h = 4 ∨ h = 8) {f origin x : Rat} {t : Int} {b k : Nat} (hf : 0 ≤ f) (f1 : f ≤ 1) (ht : Close t) (hb : b < 8) (hk : k < 5) (ho : 0 ≤ origin ∧ origin ≤ 256)
    (hx : nodeAt all (nodeStart t h) h f origin (nodeOf h b k) x) : ab (x - (mid0 f origin t b + f * h * ((k : Rat) - 2))) ≤ splitOff f reach := by
  rw [← node_place hh]
  have hs : ab (nodeStart t h) + 51 ≤ reach := by
    unfold Close at ht
    have h1 := ab_add (tile0 t) (7 / 2 - 2 * h)
    have h2 : ab (7 / 2 - 2 * (h : Rat)) ≤ 25 / 2 := by rcases hh with rfl | rfl <;> decide +kernel
    unfold nodeStart; rw [show tile0 t + 7 / 2 - 2 * (h : Rat) = tile0 t + (7 / 2 - 2 * h) by grind]; grind
  have hi : (h : Rat) * (nodeOf h b k : Nat) ≤ 92 ∧ 0 ≤ (h : Rat) * (nodeOf h b k : Nat) := by
    have a : h * nodeOf h b k ≤ 92 := by unfold nodeOf; rcases hh with rfl | rfl <;> omega
    constructor
    · exact_mod_cast a
    · exact_mod_cast Nat.zero_le _
  generalize nodeStart t h = start at *; generalize nodeOf h b k = i at *
  have rb : reach ≤ 1000000000 := by decide +kernel
  generalize reach = b' at *
  obtain ⟨p, h1, x0, h2, q, h3, h4⟩ := hx
  have a1 : ab (start * f) ≤ ab start * f := by rw [ab_mul, ab_of_nonneg hf]; exact Rat.le_refl
  have e1 := near2 h1.1 a1
  have a2 : ab ((i : Rat) * (h * f)) ≤ 92 * f := by
    rw [show (i : Rat) * (h * f) = (h * i) * f by grind, ab_of_nonneg (Rat.mul_nonneg hi.2 hf)]; exact Rat.mul_le_mul_of_nonneg_right hi.1 hf
  have e2 := near2 h3.1 a2
  have S := ab_nonneg start
  have bf := Rat.mul_le_mul_of_nonneg_right hs hf
  have sf := Rat.mul_nonneg S hf
  have bf1 : b' * f ≤ 1000000000 := by have := mul_le (show 0 ≤ b' by grind) (show (0 : Rat) ≤ 1 by decide +kernel) rb f1; grind
  have U := u2_pos
  have t1 : (ab start * f + 1) * u2 ≤ 1 / 10 := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (show _ ≤ (2000000000 : Rat) by grind) (Rat.le_of_lt U)) (by decide +kernel)
  have t2 : (92 * f + 1) * u2 ≤ 1 / 10 := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (show _ ≤ (93 : Rat) by grind) (Rat.le_of_lt U)) (by decide +kernel)
  have o1 : ab origin ≤ 256 := by rw [ab_of_nonneg ho.1]; exact ho.2
  have b1 : ab (p + origin) ≤ ab start * f + 257 := by
    have := ab_add (start * f) (p - start * f); rw [show start * f + (p - start * f) = p by grind] at this
    have := ab_add p origin; grind
  have e3 := near2 h2.1 b1
  have t3 : (ab start * f + 257 + 1) * u2 ≤ 1 / 10 := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (show _ ≤ (2000000000 : Rat) by grind) (Rat.le_of_lt U)) (by decide +kernel)
  have b2 : ab (x0 + q) ≤ ab start * f + 92 * f + 258 := by
    have := ab_add (p + origin) (x0 - (p + origin)); rw [show p + origin + (x0 - (p + origin)) = x0 by grind] at this
    have := ab_add ((i : Rat) * (h * f)) (q - i * (h * f)); rw [show (i : Rat) * (h * f) + (q - i * (h * f)) = q by grind] at this
    have := ab_add x0 q; grind
  have e4 := near2 h4.1 b2
  have v1 := ab_via x (x0 + q) (f * (start + h * i) + origin)
  have v2 := ab_add (x0 - (p + origin)) (p - start * f + (q - i * (h * f))); have v3 := ab_add (p - start * f) (q - i * (h * f))
  rw [show x0 - (p + origin) + (p - start * f + (q - i * (h * f))) = x0 + q - (f * (start + h * i) + origin) by grind] at v2
  have fin : (ab start * f + 1) * u2 + (92 * f + 1) * u2 + (ab start * f + 257 + 1) * u2 + (ab start * f + 92 * f + 258 + 1) * u2 ≤ splitOff f b' := by
    unfold splitOff
    rw [← Rat.add_mul, ← Rat.add_mul, ← Rat.add_mul]
    exact Rat.mul_le_mul_of_nonneg_right (by grind) (Rat.le_of_lt U)
  grind

/-- three sums in a row. `W` is the most that all of it can be -/
theorem add_four {p1 p2 p3 p4 a b r W : Rat} (h1 : Rounds (p1 + p2) a) (h2 : Rounds (a + p3) b) (h3 : Rounds (b + p4) r) (hW : ab p1 + ab p2 + ab p3 + ab p4 ≤ W) (W1 : W ≤ 1000000) :
    ab (r - (p1 + p2 + p3 + p4)) ≤ 3 * (u * (101 / 100 * W) + 2 * speck) := by
  have q1 := ab_nonneg p1; have q2 := ab_nonneg p2; have q3 := ab_nonneg p3; have q4 := ab_nonneg p4
  have sp : 0 ≤ speck ∧ speck ≤ 1 / 1000000 := by decide +kernel
  have U := u_pos
  have mono : ∀ {x y : Rat}, x ≤ y → u * x + speck ≤ u * y + speck := fun h => add_le (Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt U)) Rat.le_refl
  have W0 : 0 ≤ W := by grind
  have us : ∀ {x : Rat}, x ≤ W → u * x ≤ 1 / 1000 * W := fun h => by
    have := Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt U); have := Rat.mul_le_mul_of_nonneg_right (show u ≤ 1 / 1000 by decide +kernel) W0; grind
  have t : ∀ x r : Rat, ab r ≤ ab x + ab (r - x) := fun x r => by have := ab_add x (r - x); rwa [show x + (r - x) = r by grind] at this
  have s1 := ab_add p1 p2
  have e1 := h1.part (by grind)
  have m1 := us (show ab (p1 + p2) ≤ W by grind)
  have a1 := t (p1 + p2) a
  have s2 := ab_add a p3
  have e2 := h2.part (by grind)
  have m2 := mono (show ab (a + p3) ≤ 1001 / 1000 * W + speck by grind)
  have k2 := us (Rat.le_refl (a := W))
  have b1 := t (a + p3) b
  have uspeck : u * speck ≤ 1 / 1000 * speck := Rat.mul_le_mul_of_nonneg_right (by decide +kernel) sp.1
  have s3 := ab_add b p4
  have e3 := h3.part (by grind)
  have m3 := mono (show ab (b + p4) ≤ 1003 / 1000 * W + 3 * speck by grind)
  have v1 := ab_add (a - (p1 + p2)) (b - (a + p3)); have v2 := ab_add (a - (p1 + p2) + (b - (a + p3))) (r - (b + p4))
  rw [show a - (p1 + p2) + (b - (a + p3)) + (r - (b + p4)) = r - (p1 + p2 + p3 + p4) by grind] at v2
  have m1' := mono (show ab (p1 + p2) ≤ W by grind)
  have uw := Rat.mul_nonneg (Rat.le_of_lt U) W0
  grind

/-- the error of an octave at a node, for amplitude 1 -/
def nodeOff (f : Rat) : Rat := linesMost * u + (13 / 2 * (splitOff f reach + 2 * u2 + halfUnit) + 17 / 2 * (2 * u2)) + 3 * (u * (101 / 100 * (perlinMax + linesMost * u)) + 4 * speck)

/-- **An octave at a node.** `X Z` is where the node should be, which can be a bit away from `node_place` -/
theorem node_octave {amp f : Rat} {p : Perlin} {h : Nat} (hh : h = 4 ∨ h = 8) (hp : p.Ok) (hs : Scale amp) (hf : 0 ≤ f) (f1 : f ≤ 1) {tx tz : Int} (hx : Close tx) (hz : Close tz) {bx bz i j : Nat}
    (hbx : bx < 8) (hbz : bz < 8) (hi : i < 5) (hj : j < 5) {X Z r : Rat} (hX : ab (mid0 f p.a tx bx + f * h * ((i : Rat) - 2) - X) ≤ 2 * u2) (hZ : ab (mid0 f p.c tz bz + f * h * ((j : Rat) - 2) - Z) ≤ 2 * u2)
    (hr : nodeOctave all amp f h p (nodeStart tx h) (nodeStart tz h) (nodeOf h bx i) (nodeOf h bz j) r) : ab (r - amp * p.field.at X p.b Z) ≤ amp * nodeOff f := by
  obtain ⟨x, h1, z, h2, q, h3, a, h4, b, h5, h6⟩ := hr
  have ox := hp.a; have oz := hp.c
  have ex := node_where hh hf f1 hx hbx hi hp.a h1; have ez := node_where hh hf f1 hz hbz hj hp.c h2
  obtain ⟨T, M, E, o, hT⟩ := products_near hs p.field_two (D := splitOff f reach + 2 * u2) (X := X) (Z := Z) (by have := ab_via x (mid0 f p.a tx bx + f * h * ((i : Rat) - 2)) X; grind)
    (by have := ab_via z (mid0 f p.c tz bz + f * h * ((j : Rat) - 2)) Z; grind) h3
  have s0 := hs.pos; have s1 := hs.hi; have s2 := hs.lo
  have U := u_pos
  have back : ∀ y : Rat, amp * (y / amp) = y := fun y => by rw [Rat.mul_comm]; exact Rat.div_mul_cancel (by grind)
  have one : ∀ {x T M E : Rat}, MeasureProof.Off (x / amp) T M E → ab (x - amp * T) ≤ amp * (E * u) ∧ ab x ≤ amp * (M + E * u) := by
    intro x T M E h
    have h1 := Rat.mul_le_mul_of_nonneg_left h.off (Rat.le_of_lt s0); have h2 := Rat.mul_le_mul_of_nonneg_left h.most (Rat.le_of_lt s0)
    rw [← ab_mul_nonneg (Rat.le_of_lt s0)] at h1 h2
    rw [show amp * (x / amp - T) = amp * (x / amp) - amp * T by grind, back] at h1
    have := ab_add (amp * T) (x - amp * T); rw [show amp * T + (x - amp * T) = x by grind] at this
    exact ⟨h1, by grind⟩
  have a0 := one o.o0; have a1 := one o.o1; have a2 := one o.o2; have a3 := one o.o3
  have mo := Rat.mul_le_mul_of_nonneg_left o.most (Rat.le_of_lt s0)
  have eo := Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_right o.off (Rat.le_of_lt U)) (Rat.le_of_lt s0)
  have c := add_four (W := amp * (perlinMax + linesMost * u)) h4.near h5.near h6.near (by grind) (by
    have := mul_le (Rat.le_of_lt s0) (show 0 ≤ (2 : Rat) by decide +kernel) s1 (show perlinMax + linesMost * u ≤ 2 by decide +kernel); grind)
  have v1 := ab_add (q.1 - amp * T.1 + (q.2.1 - amp * T.2.1)) (q.2.2.1 - amp * T.2.2.1 + (q.2.2.2 - amp * T.2.2.2))
  have v2 := ab_add (q.1 - amp * T.1) (q.2.1 - amp * T.2.1); have v3 := ab_add (q.2.2.1 - amp * T.2.2.1) (q.2.2.2 - amp * T.2.2.2)
  rw [show q.1 - amp * T.1 + (q.2.1 - amp * T.2.1) + (q.2.2.1 - amp * T.2.2.1 + (q.2.2.2 - amp * T.2.2.2)) =
    q.1 + q.2.1 + q.2.2.1 + q.2.2.2 - amp * (T.1 + T.2.1 + T.2.2.1 + T.2.2.2) by grind] at v1
  have hT' := Rat.mul_le_mul_of_nonneg_left hT (Rat.le_of_lt s0)
  rw [← ab_mul_nonneg (Rat.le_of_lt s0), show amp * (T.1 + T.2.1 + T.2.2.1 + T.2.2.2 - p.field.at X p.b Z) = amp * (T.1 + T.2.1 + T.2.2.1 + T.2.2.2) - amp * p.field.at X p.b Z by grind] at hT'
  have v4 := ab_via r (q.1 + q.2.1 + q.2.2.1 + q.2.2.2) (amp * (T.1 + T.2.1 + T.2.2.1 + T.2.2.2))
  have v5 := ab_via r (amp * (T.1 + T.2.1 + T.2.2.1 + T.2.2.2)) (amp * p.field.at X p.b Z)
  have sp : 0 ≤ speck := by decide +kernel
  have sp2 := Rat.mul_le_mul_of_nonneg_right s2 sp
  unfold nodeOff
  generalize perlinMax + linesMost * u = W at *; generalize linesMost * u = L at *
  generalize 13 / 2 * (splitOff f reach + 2 * u2 + halfUnit) + 17 / 2 * (2 * u2) = K at *
  have e0 : ab (q.1 + q.2.1 + q.2.2.1 + q.2.2.2 - amp * (T.1 + T.2.1 + T.2.2.1 + T.2.2.2)) ≤ amp * L := by have := a0.1; have := a1.1; have := a2.1; have := a3.1; clear c v4 v5 hT' hX hZ ex ez mo; grind
  clear a0 a1 a2 a3 v1 v2 v3 eo mo hX hZ ex ez hT
  generalize amp * (T.1 + T.2.1 + T.2.2.1 + T.2.2.2) = R at *; generalize q.1 + q.2.1 + q.2.2.1 + q.2.2.2 = Q at *; generalize amp * p.field.at X p.b Z = V at *
  rw [show amp * (L + K + 3 * (u * (101 / 100 * W) + 4 * speck)) = amp * L + amp * K + (3 * (u * (101 / 100 * (amp * W)) + 2 * speck) + 12 * (amp * speck - 1 / 2 * speck)) by grind]
  generalize 3 * (u * (101 / 100 * (amp * W)) + 2 * speck) = C at *; generalize amp * K = K' at *; generalize amp * L = L' at *; generalize amp * speck = S at *
  clear h1 h2 h3 h4 h5 h6
  grind

end MeasureProof
