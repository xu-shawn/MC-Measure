import MeasureProof.NodeSum
import MeasureProof.Grid

/-! # The polynomial of a block and the noises it stands for

`block_poly_off`: for the cells that are up to 8 cells from the middle of a block, the polynomial that `fit_nodes` finds for some octaves is at most `ex + ez + partOff`
away from the exact sum of those octaves. `ex` and `ez` are what the code adds up from the table `OFF`, and `partOff` is a number that depends on nothing
but the frequencies and amplitudes. -/

namespace MeasureProof

section
variable {m : Type → Type} [Monad m] (A : Arith m)

def fiveNumbers (f : Nat → m Rat) : m (Nat → Rat) := do
  let a ← f 0
  let b ← f 1
  let c ← f 2
  let d ← f 3
  let e ← f 4
  return fiveOf a b c d e

/-- the row of `OFF`, for nodes that are `s` lattice cells apart -/
def offIndex (h : Nat) (s : Rat) : Nat :=
  if h = 4 then (if 1 / 5 < s then 0 else if 1 / 10 < s then 1 else if 1 / 20 < s then 2 else if 1 / 40 < s then 3 else 4) else (if 1 / 20 < s then 5 else if 1 / 40 < s then 6 else 7)

/-- what an octave adds to `ex` or `ez` for block `b`. (`o->amp` is a float) -/
def offTerm (amp f h : Rat) (row : List Nat) (origin start : Rat) (i : Nat) : m Rat := do
  let x ← nodeAt A start h f origin i
  let d ← fromCell A x
  let k ← A.twice 6 d
  let a ← A.float amp
  let c ← A.float (1055 / 100000000)
  A.mul (← A.mul a c) (row.getD (foldBin k.floor.toNat) 0 : Nat)
end

/-- the octaves `l` of climate value `a`, the last one first, at a node of a tile -/
def World.nodeSum (w : World) {m : Type → Type} [Monad m] (A : Arith m) (a h : Nat) (l : List Nat) (tx tz : Int) (i j : Nat) : m Rat :=
  sumOver A (fun o => nodeOctave A (amp (w.k.oct a) o) (freq (w.k.oct a) o) h (w.oct a o) (nodeStart tx h) (nodeStart tz h) i j) l
/-- the 5 x 5 nodes of a block -/
def World.nodes5 (w : World) {m : Type → Type} [Monad m] (A : Arith m) (a h : Nat) (l : List Nat) (tx tz : Int) (bx bz : Nat) : m (Nat → Nat → Rat) :=
  fivefold fun j => fiveNumbers fun k => w.nodeSum A a h l tx tz (nodeOf h bx k) (nodeOf h bz j)
/-- `ex` and `ez` for a block -/
def World.offSum (w : World) {m : Type → Type} [Monad m] (A : Arith m) (a h : Nat) (l : List Nat) (origin : Nat → Rat) (t : Int) (b : Nat) : m Rat :=
  sumOver A (fun o => let f := freq (w.k.oct a) o; offTerm A (amp (w.k.oct a) o) f h (Tables.off.getD (offIndex h (f * h)) []) (origin o) (nodeStart t h) (nodeOf h b 2)) l

theorem fiveNumbers_spec {f : Nat → Can Rat} {r : Nat → Rat} (h : fiveNumbers f r) : ∀ j < 5, f j (r j) := by
  obtain ⟨a, h0, b, h1, c, h2, d, h3, e, h4, rfl⟩ := h
  intro j hj
  rcases five_cases hj with rfl | rfl | rfl | rfl | rfl <;> assumption

/-! ## The numbers -/

/-- the length of a lattice cell is `2^gridM` node distances, for the first half of a noise -/
def gridM (o : Nat → Pitch) (h i : Nat) : Nat := (o (i / 2)).f0.den.log2 - h.log2
def nodeStep (o : Nat → Pitch) (h i : Nat) : Rat := gridStep (gridM o h i) (i % 2 == 1)
/-- the largest number in the row of an octave -/
def rowMost (o : Nat → Pitch) (h i : Nat) : Nat := (Tables.off.getD (offIndex h (freq o i * h)) []).foldl max 0

/-- what is checked for the octaves in a polynomial -/
def octaveFits (o : Nat → Pitch) (h i : Nat) : Bool :=
  decide (1 / 2 ≤ amp o i) && decide (amp o i ≤ 10000) && decide (0 ≤ freq o i) && decide (freq o i ≤ 1) && decide (ab (freq o i * h - nodeStep o h i) ≤ u2) &&
  decide (2 ≤ gridM o h i) && decide (gridM o h i ≤ 9) && (h == 4 || h == 8 && decide (4 ≤ gridM o h i)) &&
  decide (Tables.off.getD (offIndex h (freq o i * h)) [] = offRow (8 / h) (gridM o h i)) && Nat.ble (rowMost o h i) 10830

structure OctaveFits (o : Nat → Pitch) (h i : Nat) : Prop where
  scale : Scale (amp o i)
  f0 : 0 ≤ freq o i
  f1 : freq o i ≤ 1
  step : ab (freq o i * h - nodeStep o h i) ≤ u2
  grid : (8 / h = 2 ∧ 2 ≤ gridM o h i ∧ gridM o h i ≤ 9) ∨ (8 / h = 1 ∧ 4 ≤ gridM o h i ∧ gridM o h i ≤ 9)
  node : h = 4 ∨ h = 8
  row : Tables.off.getD (offIndex h (freq o i * h)) [] = offRow (8 / h) (gridM o h i)
  most : rowMost o h i ≤ 10830

theorem octaveFits_spec {o : Nat → Pitch} {h i : Nat} (hc : octaveFits o h i = true) : OctaveFits o h i := by
  unfold octaveFits at hc
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := hc
  refine ⟨⟨h1, h2⟩, h3, h4, h5, ?_, ?_, h9, Nat.le_of_ble_eq_true h10⟩
  · rcases h8 with rfl | ⟨rfl, h8⟩
    · exact Or.inl ⟨rfl, h6, h7⟩
    · exact Or.inr ⟨rfl, h8, h7⟩
  · rcases h8 with h | ⟨h, _⟩
    · exact Or.inl h
    · exact Or.inr h

theorem step_small {m : Nat} {second : Bool} (h : 2 ≤ m) (h9 : m ≤ 9) : 0 ≤ gridStep m second ∧ gridStep m second ≤ 13 / 50 := by
  have : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases second <;> decide +kernel

theorem getD_most (l : List Nat) (k : Nat) : l.getD k 0 ≤ l.foldl max 0 := by
  have key : ∀ (l : List Nat) (a k : Nat), a ≤ l.foldl max a ∧ l.getD k 0 ≤ l.foldl max a := by
    intro l
    induction l with
    | nil => intro a k; exact ⟨Nat.le_refl _, by simp⟩
    | cons b l ih =>
      intro a k
      rw [List.foldl_cons]
      have h := ih (max a b) (k - 1)
      refine ⟨by omega, ?_⟩
      cases k with
      | zero => show b ≤ _; omega
      | succ k => simpa using h.2
  exact (key l 0 k).2

/-! ## The table -/

/-- what the table says about an octave in a block, in one direction: `e` is an error that the polynomial isn't over -/
def Known (o : Nat → Pitch) (h i : Nat) (X e : Rat) : Prop :=
  0 ≤ e ∧ e ≤ (rowMost o h i : Rat) / 100000 ∧ ∃ g : Int, -(1 / 100) ≤ X - g ∧ X - g ≤ 101 / 100 ∧ ∀ x : Rat, ab x ≤ (8 / h : Nat) → fault (X - g) (nodeStep o h i) x ≤ e

/-- the error of the rounding in one term of `ex` -/
def offOff (o : Nat → Pitch) (h i : Nat) : Rat := let r : Rat := rowMost o h i; 6 * (u * (amp o i * r * (1055 / 100000000))) + 2 * (amp o i * r * speck) + 3 * (r * speck) + 2 * speck

theorem table_round1 {a E c p v : Rat} (a0 : 0 ≤ a) (a1 : a ≤ 10001) (E0 : 0 ≤ E) (E1 : E ≤ 10830) (h1 : Rounds (1055 / 100000000) c) (h2 : p = a * c ∨ Rounds (a * c) p) (h3 : v = p * E ∨ Rounds (p * E) v) :
    ab (v - a * E * (1055 / 100000000)) ≤ 4 * (u * (a * E * (1055 / 100000000))) + a * E * speck + 2 * (E * speck) + 2 * speck := by
  have U := u_pos
  have S : 0 ≤ speck ∧ speck ≤ 1 / 1000000000000 := by decide +kernel
  have e1 := h1.part (by decide +kernel)
  have q : u * ab (1055 / 100000000) + speck = u * (1055 / 100000000) + speck := by rw [ab_of_nonneg (show (0 : Rat) ≤ 1055 / 100000000 by decide +kernel)]
  have q2 : u * (1055 / 100000000) + speck ≤ 1 / 1000 * (1055 / 100000000) := by decide +kernel
  rw [q] at e1
  generalize hc : (1055 / 100000000 : Rat) = k at *
  have k0 : 0 ≤ k ∧ k ≤ 1 / 90000 := by rw [← hc]; decide +kernel
  have c1 : ab c ≤ 1001 / 1000 * k := by have := ab_add k (c - k); rw [show k + (c - k) = c by grind, ab_of_nonneg k0.1] at this; grind
  have ac : ab (a * c) ≤ 1001 / 1000 * (a * k) := by rw [ab_mul_nonneg a0]; have := Rat.mul_le_mul_of_nonneg_left c1 a0; grind
  have ak : a * k ≤ 1 / 8 := by have := mul_le a0 (show (0 : Rat) ≤ 1 / 90000 by decide +kernel) a1 k0.2; grind
  have ak0 := Rat.mul_nonneg a0 k0.1
  have e2 := near_of_exact h2 (by grind)
  have m2 := Rat.mul_le_mul_of_nonneg_left ac (Rat.le_of_lt U)
  have us : u * (1001 / 1000 * (a * k)) ≤ 1 / 1000 * (a * k) := by
    have := Rat.mul_le_mul_of_nonneg_right (show u * (1001 / 1000) ≤ 1 / 1000 by decide +kernel) ak0; grind
  have p1 : ab p ≤ 1002 / 1000 * (a * k) + speck := by have := ab_add (a * c) (p - a * c); rw [show a * c + (p - a * c) = p by grind] at this; grind
  have pE : ab (p * E) ≤ (1002 / 1000 * (a * k) + speck) * E := by rw [ab_mul, ab_of_nonneg E0]; exact Rat.mul_le_mul_of_nonneg_right p1 E0
  have big : (1002 / 1000 * (a * k) + speck) * E ≤ 16777216 := by
    have := mul_le (show 0 ≤ 1002 / 1000 * (a * k) + speck by grind) (show (0 : Rat) ≤ 10830 by decide +kernel) (show _ ≤ (1 : Rat) by grind) E1; grind
  have e3 := near_of_exact h3 (by grind)
  have m3 := Rat.mul_le_mul_of_nonneg_left pE (Rat.le_of_lt U)
  -- the three errors
  have t1 : ab (a * E * (c - k)) ≤ a * E * (u * k + speck) := by rw [ab_mul_nonneg (Rat.mul_nonneg a0 E0)]; exact Rat.mul_le_mul_of_nonneg_left e1 (Rat.mul_nonneg a0 E0)
  have t2 : ab (E * (p - a * c)) ≤ E * (u * (1001 / 1000 * (a * k)) + speck) := by rw [ab_mul_nonneg E0]; exact Rat.mul_le_mul_of_nonneg_left (by grind) E0
  have v1 := ab_add (a * E * (c - k) + E * (p - a * c)) (v - p * E); have v2 := ab_add (a * E * (c - k)) (E * (p - a * c))
  rw [show a * E * (c - k) + E * (p - a * c) + (v - p * E) = v - a * E * k by grind] at v1
  have uE : u * (speck * E) ≤ 1 / 2 * (E * speck) := by
    have := Rat.mul_le_mul_of_nonneg_right (show u ≤ 1 / 2 by decide +kernel) (Rat.mul_nonneg S.1 E0); grind
  have B0 := Rat.mul_nonneg (Rat.le_of_lt U) (Rat.mul_nonneg (Rat.mul_nonneg a0 E0) k0.1)
  have F0 := Rat.mul_nonneg E0 S.1
  have r1 : a * E * (u * k + speck) = u * (a * E * k) + a * E * speck := by grind
  have r2 : E * (u * (1001 / 1000 * (a * k)) + speck) = 1001 / 1000 * (u * (a * E * k)) + E * speck := by grind
  have r3 : u * ((1002 / 1000 * (a * k) + speck) * E) = 1002 / 1000 * (u * (a * E * k)) + u * (speck * E) := by grind
  rw [r1] at t1; rw [r2] at t2; rw [r3] at m3
  generalize u * (a * E * k) = B at *; generalize a * E * speck = C at *; generalize E * speck = F at *; generalize u * (speck * E) = H at *
  clear r1 r2 r3 big pE p1 us m2 e2 ak ac c1 e1 q2 h1 h2 h3
  grind

theorem table_round {a a' E c p v : Rat} (a0 : 0 ≤ a) (a1 : a ≤ 10000) (E0 : 0 ≤ E) (E1 : E ≤ 10830) (h0 : Rounds a a' ∧ KeepsEnds a a') (h1 : Rounds (1055 / 100000000) c) (h2 : p = a' * c ∨ Rounds (a' * c) p)
    (h3 : v = p * E ∨ Rounds (p * E) v) : ab (v - a * E * (1055 / 100000000)) ≤ 6 * (u * (a * E * (1055 / 100000000))) + 2 * (a * E * speck) + 3 * (E * speck) + 2 * speck := by
  have S : 0 ≤ speck ∧ speck ≤ 1 / 1000000000000 := by decide +kernel
  have e := h0.1.part (by rw [ab_of_nonneg a0]; grind)
  rw [ab_of_nonneg a0] at e
  have ua : u * a ≤ 1 / 1000 * a := Rat.mul_le_mul_of_nonneg_right (by decide +kernel) a0
  have ua1 : u * a ≤ 1 / 1000 := by have := Rat.mul_le_mul_of_nonneg_left a1 (Rat.le_of_lt u_pos); exact Rat.le_trans this (by decide +kernel)
  have e' := ab_le.1 e
  have r := table_round1 (h0.2.1 a0) (by grind) E0 E1 h1 h2 h3
  have k0 : (0 : Rat) ≤ 1055 / 100000000 ∧ (1055 / 100000000 : Rat) ≤ 1 / 90000 := by decide +kernel
  generalize (1055 / 100000000 : Rat) = k at *
  have Ek := Rat.mul_nonneg E0 k0.1
  have aE := Rat.mul_nonneg a0 E0
  have US := Rat.mul_nonneg (Rat.le_of_lt u_pos) S.1
  -- the amplitude with one more rounding
  have d1 : ab (a' * E * k - a * E * k) ≤ (u * a + speck) * (E * k) := by
    rw [show a' * E * k - a * E * k = (E * k) * (a' - a) by grind, ab_mul_nonneg Ek]; have := Rat.mul_le_mul_of_nonneg_left e Ek; grind
  have a2 : a' ≤ 1001 / 1000 * a + speck := by grind
  have m1 : u * (a' * E * k) ≤ 1001 / 1000 * (u * (a * E * k)) + u * speck * (E * k) := by
    have := Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_right a2 Ek) (Rat.le_of_lt u_pos); grind
  have m2 : a' * E * speck ≤ 1001 / 1000 * (a * E * speck) + speck * (E * speck) := by
    have := Rat.mul_le_mul_of_nonneg_right a2 (Rat.mul_nonneg E0 S.1); grind
  have s1 : speck * (E * k) ≤ 1 / 1000 * (E * speck) := by
    have := Rat.mul_le_mul_of_nonneg_left (show k ≤ 1 / 1000 by grind) (Rat.mul_nonneg E0 S.1); grind
  have s2 : u * speck * (E * k) ≤ 1 / 1000 * (E * speck) := by
    have := Rat.mul_le_mul_of_nonneg_right (show u ≤ 1 by decide +kernel) (Rat.mul_nonneg S.1 Ek); grind
  have s3 : speck * (E * speck) ≤ 1 / 1000 * (E * speck) := Rat.mul_le_mul_of_nonneg_right (by decide +kernel) (Rat.mul_nonneg E0 S.1)
  have v1 := ab_via v (a' * E * k) (a * E * k)
  have d2 : (u * a + speck) * (E * k) = u * (a * E * k) + speck * (E * k) := by grind
  rw [d2] at d1
  have B0 : 0 ≤ u * (a * E * k) := Rat.mul_nonneg (Rat.le_of_lt u_pos) (Rat.mul_nonneg aE k0.1)
  have C0 := Rat.mul_nonneg aE S.1
  have F0 := Rat.mul_nonneg E0 S.1
  generalize u * (a * E * k) = B at *; generalize u * (a' * E * k) = B' at *; generalize a * E * speck = C at *; generalize a' * E * speck = C' at *; generalize speck * (E * speck) = G at *
  generalize speck * (E * k) = H at *; generalize u * speck * (E * k) = I at *; generalize E * speck = F at *
  generalize ab (v - a * E * k) = V at *; generalize ab (v - a' * E * k) = V' at *; generalize ab (a' * E * k - a * E * k) = W at *
  clear d2 e e' ua ua1 a2 h0 h1 h2 h3 Ek aE US
  grind

theorem off_term {o : Nat → Pitch} {h i b : Nat} {t : Int} {origin v : Rat} (hf : OctaveFits o h i) (ht : Close t) (hb : b < 8) (ho : 0 ≤ origin ∧ origin ≤ 256)
    (hv : offTerm all (amp o i) (freq o i) h (Tables.off.getD (offIndex h (freq o i * h)) []) origin (nodeStart t h) (nodeOf h b 2) v) :
    ∃ e, Known o h i (mid0 (freq o i) origin t b) e ∧ ab (v - amp o i * (1055 / 1000 * e)) ≤ offOff o h i := by
  obtain ⟨x, h1, d, h2, k, h3, a', h7, c, h4, p, h5, h6⟩ := hv
  have X := node_where hf.node hf.f0 hf.f1 ht hb (k := 2) (by omega) ho h1
  rw [show ((2 : Nat) : Rat) - 2 = 0 by decide +kernel, Rat.mul_zero, Rat.add_zero] at X
  have D := fromCell_off h2
  have h3 : k = ((2 ^ 6 : Nat) : Rat) * d := h3
  rw [show ((2 ^ 6 : Nat) : Rat) = 64 from rfl] at h3
  have tiny : splitOff (freq o i) reach + halfUnit ≤ 1 / 1048576 := by
    have : splitOff (freq o i) reach ≤ 3 * (reach * 1 + 258) * u2 := by
      unfold splitOff
      have := Rat.mul_le_mul_of_nonneg_left hf.f1 (show 0 ≤ reach by decide +kernel)
      exact Rat.mul_le_mul_of_nonneg_right (by grind) (Rat.le_of_lt u2_pos)
    exact Rat.le_trans (add_le this Rat.le_refl) (by decide +kernel)
  have near : ab (d - (mid0 (freq o i) origin t b - x.floor)) ≤ 1 / 1048576 := by
    have := ab_add (x.floor + d - x) (x - mid0 (freq o i) origin t b)
    rw [show x.floor + d - x + (x - mid0 (freq o i) origin t b) = d - (mid0 (freq o i) origin t b - x.floor) by grind] at this
    grind
  generalize mid0 (freq o i) origin t b = Y at *
  have nb := ab_le.1 near
  -- the bin
  have k0 : 0 ≤ k := by grind
  have k1 : k ≤ 64 := by grind
  have kf := floor_spec k; have kl := Rat.lt_floor (x := k)
  have K0 : 0 ≤ k.floor := Rat.le_floor_iff.2 k0
  have K1 : k.floor ≤ 64 := by have : (k.floor : Rat) ≤ (64 : Int) := Rat.le_trans kf.1 k1; exact_mod_cast this
  obtain ⟨n, hn⟩ : ∃ n : Nat, k.floor = n := ⟨k.floor.toNat, by omega⟩
  have en : (k.floor : Rat) = (n : Rat) := by rw [hn]; rfl
  rw [en] at kf
  rw [show k.floor.toNat = n by omega] at h6
  have most := getD_most (Tables.off.getD (offIndex h (freq o i * h)) []) (foldBin n)
  have mostR : (((Tables.off.getD (offIndex h (freq o i * h)) []).getD (foldBin n) 0 : Nat) : Rat) ≤ rowMost o h i := by exact_mod_cast most
  have small : (rowMost o h i : Rat) ≤ 10830 := by have : ((rowMost o h i : Nat) : Rat) ≤ (10830 : Nat) := by exact_mod_cast hf.most
                                                   exact this
  have e0 : (0 : Rat) ≤ ((Tables.off.getD (offIndex h (freq o i * h)) []).getD (foldBin n) 0 : Nat) := by exact_mod_cast Nat.zero_le _
  refine ⟨(((Tables.off.getD (offIndex h (freq o i * h)) []).getD (foldBin n) 0 : Nat) : Rat) / 100000, ⟨by grind, by grind, x.floor, by grind, by grind, fun y hy => ?_⟩, ?_⟩
  · have G := grid_off (R := 8 / h) (m := gridM o h i) (k := n) (second := i % 2 == 1) (t := Y - x.floor) (x := y) hf.grid (by omega) (by grind) (by grind) (by grind) (ab_le.1 hy).1 (ab_le.1 hy).2
    rw [hf.row]; exact G
  · have r := table_round (Rat.le_of_lt hf.scale.pos) hf.scale.hi e0 (Rat.le_trans mostR small) h7 h4.1 h5 h6
    generalize (((Tables.off.getD (offIndex h (freq o i * h)) []).getD (foldBin n) 0 : Nat) : Rat) = E at *
    have a0 := Rat.le_of_lt hf.scale.pos
    have S : 0 ≤ speck := by decide +kernel
    have w1 := Rat.mul_le_mul_of_nonneg_left mostR a0
    have w2 := Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_right w1 (show (0 : Rat) ≤ 1055 / 100000000 by decide +kernel)) (Rat.le_of_lt u_pos)
    have w3 := Rat.mul_le_mul_of_nonneg_right w1 S; have w4 := Rat.mul_le_mul_of_nonneg_right mostR S
    rw [show amp o i * (1055 / 1000 * (E / 100000)) = amp o i * E * (1055 / 100000000) by grind]
    refine Rat.le_trans r ?_
    unfold offOff; dsimp only; grind

/-! ## Sums over the octaves -/

/-- a sum of numbers that are each near something that is only known to exist -/
theorem sumOver_some {t : Nat → Can Rat} {P : Nat → Rat → Prop} {X : Nat → Rat → Rat} {mm e : Nat → Rat} {T : Rat} (T1 : T ≤ 1048576) (T0 : 0 ≤ T) {l : List Nat} {r : Rat} (hl : l.Nodup)
    (ht : ∀ i ∈ l, ∀ v, t i v → ∃ x, P i x ∧ ab (v - X i x) ≤ e i ∧ ab (X i x) ≤ mm i) (he : ∀ i ∈ l, 0 ≤ e i) (hT : lsum mm l + sumOff T e l ≤ T) (h : sumOver all t l r) :
    ∃ x : Nat → Rat, (∀ i ∈ l, P i (x i)) ∧ ab (r - lsum (fun i => X i (x i)) l) ≤ sumOff T e l := by
  -- the numbers that were added
  have pick : ∀ {l : List Nat} {r : Rat}, l.Nodup → sumOver all t l r → ∃ v : Nat → Rat, (∀ i ∈ l, t i (v i)) ∧ sumOver all (fun i => fun y => y = v i) l r := by
    intro l
    induction l with
    | nil => intro r _ h; exact ⟨fun _ => 0, fun i hi => by simp at hi, h⟩
    | cons a l ih =>
      intro r hn ⟨s, h1, y, h2, h3⟩
      rw [List.nodup_cons] at hn
      obtain ⟨v, hv, hs⟩ := ih hn.2 h1
      obtain ⟨w, w0, w1⟩ : ∃ w : Nat → Rat, w a = y ∧ ∀ i, i ≠ a → w i = v i := ⟨fun i => if i = a then y else v i, ite_eq_left rfl, fun i hi => ite_eq_right hi⟩
      have same : ∀ {l : List Nat} {s : Rat}, a ∉ l → sumOver all (fun i => fun y => y = v i) l s → sumOver all (fun i => fun z => z = w i) l s := by
        intro l
        induction l with
        | nil => intro s _ h; exact h
        | cons b l ih =>
          intro s hb ⟨s', k1, y', k2, k3⟩
          rw [List.mem_cons, not_or] at hb
          exact ⟨s', ih hb.2 k1, y', (show y' = v b from k2).trans (w1 b fun h => hb.1 h.symm).symm, k3⟩
      refine ⟨w, fun i hi => ?_, s, same hn.1 hs, y, w0.symm, h3⟩
      rcases List.mem_cons.1 hi with h | h
      · subst h; have : t i (w i) = t i y := by rw [w0]
        exact this ▸ h2
      · have e := w1 i fun e => hn.1 (by rw [← e]; exact h)
        have : t i (w i) = t i (v i) := by rw [e]
        exact this ▸ hv i h
  obtain ⟨v, hv, hs⟩ := pick hl h
  have all' : ∀ i, ∃ x, i ∈ l → P i x ∧ ab (v i - X i x) ≤ e i ∧ ab (X i x) ≤ mm i := fun i => by
    by_cases hi : i ∈ l
    · obtain ⟨x, hx⟩ := ht i hi _ (hv i hi); exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun h => absurd h hi⟩
  obtain ⟨x, hx⟩ := Classical.axiomOfChoice all'
  exact ⟨x, fun i hi => (hx i hi).1, sumOver_off (X := fun i => X i (x i)) T1 T0 (fun i hi y hy => by rw [show y = v i from hy]; exact (hx i hi).2.1) (fun i hi => (hx i hi).2.2) he hT hs⟩

theorem lsum_mul (c : Rat) (f : Nat → Rat) (l : List Nat) : lsum (fun i => c * f i) l = c * lsum f l := by
  induction l with
  | nil => show (0 : Rat) = c * 0; rw [Rat.mul_zero]
  | cons a l ih => show lsum _ l + c * f a = c * (lsum f l + f a); rw [ih, Rat.mul_add]
theorem lsum_add (f g : Nat → Rat) (l : List Nat) : lsum (fun i => f i + g i) l = lsum f l + lsum g l := by
  induction l with
  | nil => show (0 : Rat) = 0 + 0; rw [Rat.add_zero]
  | cons a l ih => show lsum _ l + (f a + g a) = lsum f l + f a + (lsum g l + g a); rw [ih]; grind
theorem lsum_sub (f g : Nat → Rat) (l : List Nat) : lsum (fun i => f i - g i) l = lsum f l - lsum g l := by
  induction l with
  | nil => show (0 : Rat) = 0 - 0; grind
  | cons a l ih => show lsum _ l + (f a - g a) = lsum f l + f a - (lsum g l + g a); rw [ih]; grind
theorem lsum_congr {f g : Nat → Rat} {l : List Nat} (h : ∀ i ∈ l, f i = g i) : lsum f l = lsum g l := by
  induction l with
  | nil => rfl
  | cons a l ih => show lsum f l + f a = lsum g l + g a; rw [ih fun i hi => h i (List.mem_cons_of_mem _ hi), h a List.mem_cons_self]
/-- two sums where every part is near -/
theorem lsum_near {f g e : Nat → Rat} {l : List Nat} (h : ∀ i ∈ l, ab (f i - g i) ≤ e i) : ab (lsum f l - lsum g l) ≤ lsum e l := by
  rw [← lsum_sub]; exact Rat.le_trans (ab_lsum _ _) (lsum_le h)
theorem through2_lsum (g : Nat → Nat → Nat → Rat) (x z : Rat) (l : List Nat) : through2 (fun j k => lsum (fun i => g i j k) l) x z = lsum (fun i => through2 (g i) x z) l := by
  induction l with
  | nil =>
    show (sum 5 fun j => sum 5 fun k => 0 * (lag k x * lag j z)) = 0
    simp only [Rat.zero_mul, sum_zero]
  | cons a l ih => show through2 (fun j k => lsum (fun i => g i j k) l + g a j k) x z = _ + _; rw [through2_add, ih]

/-! ## The bounds for a part of the octaves -/

section
variable (o : Nat → Pitch) (h : Nat) (l : List Nat)

/-- the most that they can be together, and how far a node can be off -/
def partMost : Rat := lsum (fun i => amp o i * perlinMax) l
def nodesOff : Rat := sumOff (partMost o l + 1) (fun i => amp o i * nodeOff (freq o i)) l
/-- how much two nodes next to each other can differ, and three nodes bend -/
def partSlope : Rat := lsum (fun i => amp o i * (13 / 2 * nodeStep o h i)) l + 2 * nodesOff o l
def partBend : Rat := lsum (fun i => amp o i * (20 * (nodeStep o h i * nodeStep o h i))) l + 4 * nodesOff o l
/-- the coefficients of the polynomial -/
def partEst : Nat → Nat → Est := fitEst (4 / h) (partMost o l + nodesOff o l) (partSlope o h l) (partBend o h l)
/-- the rounding of `ex` and `ez` -/
def tableMost : Rat := lsum (fun i => amp o i * (1055 / 1000 * ((rowMost o h i : Rat) / 100000))) l + 1
def tableOff : Rat := sumOff (tableMost o h l) (offOff o h) l
/-- all errors but those in the table. `e` is for the place in the block -/
def partOff (e : Rat) : Rat := firstOff (4 / h) (partMost o l + nodesOff o l) (partSlope o h l) (partBend o h l) + gain (8 / h) * gain (8 / h) * nodesOff o l +
  lsum (fun i => amp o i * (13 / 2 * (4 * freq o i * e + 2 * u2))) l + 2 * tableOff o h l

def partFits : Bool := l.all (octaveFits o h) && decide (partMost o l + 1 ≤ 1048576) && decide (nodesOff o l ≤ 1) && decide (tableMost o h l ≤ 1048576) && decide (tableOff o h l ≤ 1) &&
  (h == 4 || h == 8) && fitFits (4 / h) (partMost o l + nodesOff o l) (partSlope o h l) (partBend o h l)
end

structure PartFits (o : Nat → Pitch) (h : Nat) (l : List Nat) : Prop where
  octave : ∀ i ∈ l, OctaveFits o h i
  most : partMost o l + 1 ≤ 1048576
  nodes : nodesOff o l ≤ 1
  tableMost : tableMost o h l ≤ 1048576
  table : tableOff o h l ≤ 1
  dist : h = 4 ∨ h = 8
  fit : fitFits (4 / h) (partMost o l + nodesOff o l) (partSlope o h l) (partBend o h l) = true

theorem partFits_spec {o : Nat → Pitch} {h : Nat} {l : List Nat} (hc : partFits o h l = true) : PartFits o h l := by
  unfold partFits at hc
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hc
  exact ⟨fun i hi => octaveFits_spec (hc.1.1.1.1.1.1 i hi), hc.1.1.1.1.1.2, hc.1.1.1.1.2, hc.1.1.1.2, hc.1.1.2, hc.1.2, hc.2⟩

/-! ## The nodes -/

/-- an octave around a block: `x` and `z` are places on its lattice, from where the middle of the block is -/
def World.atBlock (w : World) (a : Nat) (tx tz : Int) (bx bz i : Nat) (x z : Rat) : Rat :=
  (w.oct a i).field.at (mid0 (freq (w.k.oct a) i) (w.oct a i).a tx bx + x) (w.oct a i).b (mid0 (freq (w.k.oct a) i) (w.oct a i).c tz bz + z)

/-- what a node should be -/
def World.node (w : World) (a h : Nat) (l : List Nat) (tx tz : Int) (bx bz j k : Nat) : Rat :=
  lsum (fun i => amp (w.k.oct a) i * w.atBlock a tx tz bx bz i (nodeStep (w.k.oct a) h i * ((k : Rat) - 2)) (nodeStep (w.k.oct a) h i * ((j : Rat) - 2))) l

theorem OctaveFits.step_le {o : Nat → Pitch} {h i : Nat} (hf : OctaveFits o h i) : 0 ≤ nodeStep o h i ∧ nodeStep o h i ≤ 13 / 50 := by
  have := hf.grid; exact step_small (by omega) (by omega)

theorem amp_near {a x y e : Rat} (ha : 0 ≤ a) (h : ab (x - y) ≤ e) : ab (a * x - a * y) ≤ a * e := by
  rw [show a * x - a * y = a * (x - y) by grind, ab_mul_nonneg ha]; exact Rat.mul_le_mul_of_nonneg_left h ha

section
variable {w : World} {a h : Nat} {l : List Nat} {tx tz : Int} {bx bz : Nat}

theorem nodes_near (hw : w.Ok) (hf : PartFits (w.k.oct a) h l) (hx : Close tx) (hz : Close tz) (hbx : bx < 8) (hbz : bz < 8) {g : Nat → Nat → Rat} (hg : w.nodes5 all a h l tx tz bx bz g) :
    ∀ j < 5, ∀ k < 5, ab (g j k - w.node a h l tx tz bx bz j k) ≤ nodesOff (w.k.oct a) l ∧ ab (w.node a h l tx tz bx bz j k) ≤ partMost (w.k.oct a) l := by
  intro j hj k hk
  have hr := fiveNumbers_spec (fivefold_spec hg j hj) k hk
  have pos : ∀ i ∈ l, 0 ≤ amp (w.k.oct a) i := fun i hi => Rat.le_of_lt (hf.octave i hi).scale.pos
  have p0 : 0 ≤ partMost (w.k.oct a) l := lsum_nonneg fun i hi => Rat.mul_nonneg (pos i hi) (by decide +kernel)
  have most : ∀ i ∈ l, ∀ x z, ab (amp (w.k.oct a) i * w.atBlock a tx tz bx bz i x z) ≤ amp (w.k.oct a) i * perlinMax := fun i hi x z => by
    rw [ab_mul_nonneg (pos i hi)]; exact Rat.mul_le_mul_of_nonneg_left (field_le (w.oct a i).field_two _ _ _) (pos i hi)
  have n : ∀ k : Nat, k < 5 → ab ((k : Rat) - 2) ≤ 2 := by
    intro k hk
    have a : (0 : Rat) ≤ k := by exact_mod_cast Nat.zero_le k
    have b : (k : Rat) ≤ 4 := by exact_mod_cast (by omega : k ≤ 4)
    rw [ab_le]; constructor <;> grind
  have off0 : ∀ i ∈ l, 0 ≤ nodeOff (freq (w.k.oct a) i) := by
    intro i hi
    have s0 : 0 ≤ splitOff (freq (w.k.oct a) i) reach := by
      unfold splitOff; have := Rat.mul_nonneg (show 0 ≤ reach by decide +kernel) (hf.octave i hi).f0; exact Rat.mul_nonneg (by grind) (Rat.le_of_lt u2_pos)
    have c : 0 ≤ linesMost * u ∧ 0 ≤ 2 * u2 + halfUnit ∧ 0 ≤ 17 / 2 * (2 * u2) ∧ 0 ≤ 3 * (u * (101 / 100 * (perlinMax + linesMost * u)) + 4 * speck) := by decide +kernel
    unfold nodeOff; grind
  constructor
  · refine sumOver_off (X := fun i => amp (w.k.oct a) i * w.atBlock a tx tz bx bz i (nodeStep (w.k.oct a) h i * ((k : Rat) - 2)) (nodeStep (w.k.oct a) h i * ((j : Rat) - 2)))
      (mm := fun i => amp (w.k.oct a) i * perlinMax) hf.most (by grind) (fun i hi v hv => ?_) (fun i hi => most i hi _ _) (fun i hi => Rat.mul_nonneg (pos i hi) (off0 i hi)) (by
        have := hf.nodes; exact add_le Rat.le_refl this) hr
    have o := hf.octave i hi
    have near : ∀ c : Rat, ∀ k : Nat, k < 5 → ab (c + freq (w.k.oct a) i * h * ((k : Rat) - 2) - (c + nodeStep (w.k.oct a) h i * ((k : Rat) - 2))) ≤ 2 * u2 := by
      intro c k hk
      have := ab_mul_le o.step (n k hk)
      rw [show c + freq (w.k.oct a) i * h * ((k : Rat) - 2) - (c + nodeStep (w.k.oct a) h i * ((k : Rat) - 2)) = (freq (w.k.oct a) i * h - nodeStep (w.k.oct a) h i) * ((k : Rat) - 2) by grind]; grind
    exact node_octave hf.dist (hw.oct a i) o.scale o.f0 o.f1 hx hz hbx hbz hk hj (near _ k hk) (near _ j hj) hv
  · exact Rat.le_trans (ab_lsum _ _) (lsum_le fun i hi => most i hi _ _)

theorem nodes_flat (hw : w.Ok) (hf : PartFits (w.k.oct a) h l) (hx : Close tx) (hz : Close tz) (hbx : bx < 8) (hbz : bz < 8) {g : Nat → Nat → Rat} (hg : w.nodes5 all a h l tx tz bx bz g) :
    Nodes5 g (partMost (w.k.oct a) l + nodesOff (w.k.oct a) l) (partSlope (w.k.oct a) h l) (partBend (w.k.oct a) h l) := by
  have N := nodes_near hw hf hx hz hbx hbz hg
  have pos : ∀ i ∈ l, 0 ≤ amp (w.k.oct a) i := fun i hi => Rat.le_of_lt (hf.octave i hi).scale.pos
  have most : ∀ j < 5, ∀ k < 5, ab (g j k) ≤ partMost (w.k.oct a) l + nodesOff (w.k.oct a) l := fun j hj k hk => by
    have := N j hj k hk; have := ab_add (w.node a h l tx tz bx bz j k) (g j k - w.node a h l tx tz bx bz j k)
    rw [show w.node a h l tx tz bx bz j k + (g j k - w.node a h l tx tz bx bz j k) = g j k by grind] at this; grind
  have c1 : ∀ k : Nat, ((k + 1 : Nat) : Rat) - 2 = (k : Rat) - 2 + 1 := fun k => by push_cast; grind
  have c2 : ∀ k : Nat, ((k + 2 : Nat) : Rat) - 2 = (k : Rat) - 2 + 1 + 1 := fun k => by push_cast; grind
  -- two of them, and three
  have two : ∀ {x y X Y e E : Rat}, ab (x - X) ≤ e → ab (y - Y) ≤ e → ab (Y - X) ≤ E → ab (y - x) ≤ E + 2 * e := by
    intro x y X Y e E h1 h2 h3
    have := ab_add (y - Y - (x - X)) (Y - X); have := ab_sub (y - Y) (x - X); rw [show y - Y - (x - X) + (Y - X) = y - x by grind] at *; grind
  have three : ∀ {x y z X Y Z e E : Rat}, ab (x - X) ≤ e → ab (y - Y) ≤ e → ab (z - Z) ≤ e → ab (X - 2 * Y + Z) ≤ E → ab (x - 2 * y + z) ≤ E + 4 * e := by
    intro x y z X Y Z e E h1 h2 h3 h4
    have h5 : ab (2 * (y - Y)) ≤ 2 * e := by rw [ab_mul_nonneg (by decide +kernel)]; grind
    have := ab_add (x - X - 2 * (y - Y) + (z - Z)) (X - 2 * Y + Z); have := ab_add (x - X - 2 * (y - Y)) (z - Z); have := ab_sub (x - X) (2 * (y - Y))
    rw [show x - X - 2 * (y - Y) + (z - Z) + (X - 2 * Y + Z) = x - 2 * y + z by grind] at *; grind
  have zero : ∀ x : Rat, ab (x - x) = 0 := fun x => by rw [show x - x = 0 by grind, ab_zero]
  have bends : ∀ {j j' j'' k k' k'' : Nat}, (∀ i ∈ l, ab (w.atBlock a tx tz bx bz i (nodeStep (w.k.oct a) h i * ((k : Rat) - 2)) (nodeStep (w.k.oct a) h i * ((j : Rat) - 2)) -
      2 * w.atBlock a tx tz bx bz i (nodeStep (w.k.oct a) h i * ((k' : Rat) - 2)) (nodeStep (w.k.oct a) h i * ((j' : Rat) - 2)) +
      w.atBlock a tx tz bx bz i (nodeStep (w.k.oct a) h i * ((k'' : Rat) - 2)) (nodeStep (w.k.oct a) h i * ((j'' : Rat) - 2))) ≤ 20 * (nodeStep (w.k.oct a) h i * nodeStep (w.k.oct a) h i)) →
      ab (w.node a h l tx tz bx bz j k - 2 * w.node a h l tx tz bx bz j' k' + w.node a h l tx tz bx bz j'' k'') ≤
        lsum (fun i => amp (w.k.oct a) i * (20 * (nodeStep (w.k.oct a) h i * nodeStep (w.k.oct a) h i))) l := by
    intro j j' j'' k k' k'' H
    unfold World.node
    rw [← lsum_mul, ← lsum_sub, ← lsum_add]
    refine Rat.le_trans (ab_lsum _ _) (lsum_le fun i hi => ?_)
    rw [show ∀ c x y z : Rat, c * x - 2 * (c * y) + c * z = c * (x - 2 * y + z) from fun c x y z => by grind, ab_mul_nonneg (pos i hi)]
    exact Rat.mul_le_mul_of_nonneg_left (H i hi) (pos i hi)
  refine ⟨fun j hj => ⟨fun k hk => most j hj k hk, fun k hk => ?_, fun k hk => ?_⟩, fun k hk => ⟨fun j hj => most j hj k hk, fun j hj => ?_, fun j hj => ?_⟩⟩
  · refine two (N j hj k (by omega)).1 (N j hj (k + 1) (by omega)).1 (lsum_near fun i hi => amp_near (pos i hi) ?_)
    have s := (hf.octave i hi).step_le
    refine field_slope (w.oct a i).field_two ?_ (by rw [zero]; exact s.1)
    rw [c1, show ∀ m s x : Rat, m + s * (x + 1) - (m + s * x) = s from fun m s x => by grind, ab_of_nonneg s.1]; exact Rat.le_refl
  · refine three (N j hj k (by omega)).1 (N j hj (k + 1) (by omega)).1 (N j hj (k + 2) (by omega)).1 (bends fun i hi => ?_)
    have s := (hf.octave i hi).step_le
    have b := field_bend_x (w.oct a i).field_two (X := mid0 (freq (w.k.oct a) i) (w.oct a i).a tx bx + nodeStep (w.k.oct a) h i * (((k + 1 : Nat) : Rat) - 2)) (Y := (w.oct a i).b)
      (Z := mid0 (freq (w.k.oct a) i) (w.oct a i).c tz bz + nodeStep (w.k.oct a) h i * ((j : Rat) - 2)) s.1 (by grind)
    rw [c1, show ∀ m s x : Rat, m + s * (x + 1) - s = m + s * x from fun m s x => by grind, show ∀ m s x : Rat, m + s * (x + 1) + s = m + s * (x + 1 + 1) from fun m s x => by grind, ← c2, ← c1] at b
    exact b
  · refine two (N j (by omega) k hk).1 (N (j + 1) (by omega) k hk).1 (lsum_near fun i hi => amp_near (pos i hi) ?_)
    have s := (hf.octave i hi).step_le
    refine field_slope (w.oct a i).field_two (by rw [zero]; exact s.1) ?_
    rw [c1, show ∀ m s x : Rat, m + s * (x + 1) - (m + s * x) = s from fun m s x => by grind, ab_of_nonneg s.1]; exact Rat.le_refl
  · refine three (N j (by omega) k hk).1 (N (j + 1) (by omega) k hk).1 (N (j + 2) (by omega) k hk).1 (bends fun i hi => ?_)
    have s := (hf.octave i hi).step_le
    have b := field_bend_z (w.oct a i).field_two (X := mid0 (freq (w.k.oct a) i) (w.oct a i).a tx bx + nodeStep (w.k.oct a) h i * ((k : Rat) - 2)) (Y := (w.oct a i).b)
      (Z := mid0 (freq (w.k.oct a) i) (w.oct a i).c tz bz + nodeStep (w.k.oct a) h i * (((j + 1 : Nat) : Rat) - 2)) s.1 (by grind)
    rw [c1, show ∀ m s x : Rat, m + s * (x + 1) - s = m + s * x from fun m s x => by grind, show ∀ m s x : Rat, m + s * (x + 1) + s = m + s * (x + 1 + 1) from fun m s x => by grind, ← c2, ← c1] at b
    exact b

/-! ## The polynomial -/

/-- the climate value `a` from the octaves `l` only, at a place in cells -/
def World.some (w : World) (a : Nat) (l : List Nat) (X Z : Rat) : Rat := lsum (fun i => amp (w.k.oct a) i * (w.oct a i).exact (freq (w.k.oct a) i) X Z) l

/-- what `ex` and `ez` are the sum of -/
theorem table_sum (hf : PartFits (w.k.oct a) h l) (hl : l.Nodup) {t : Int} {b : Nat} (ht : Close t) (hb : b < 8) {origin : Nat → Rat} (ho : ∀ i, 0 ≤ origin i ∧ origin i ≤ 256) {r : Rat}
    (hr : w.offSum all a h l origin t b r) : ∃ e : Nat → Rat, (∀ i ∈ l, Known (w.k.oct a) h i (mid0 (freq (w.k.oct a) i) (origin i) t b) (e i)) ∧
      ab (r - lsum (fun i => amp (w.k.oct a) i * (1055 / 1000 * e i)) l) ≤ tableOff (w.k.oct a) h l ∧ ab r ≤ tableMost (w.k.oct a) h l := by
  have pos : ∀ i ∈ l, 0 ≤ amp (w.k.oct a) i := fun i hi => Rat.le_of_lt (hf.octave i hi).scale.pos
  have r0 : ∀ i, (0 : Rat) ≤ (rowMost (w.k.oct a) h i : Rat) := fun i => by exact_mod_cast Nat.zero_le _
  have sp : 0 ≤ speck := by decide +kernel
  have m0 : 0 ≤ tableMost (w.k.oct a) h l := by
    have : 0 ≤ lsum (fun i => amp (w.k.oct a) i * (1055 / 1000 * ((rowMost (w.k.oct a) h i : Rat) / 100000))) l := lsum_nonneg fun i hi => Rat.mul_nonneg (pos i hi) (by have := r0 i; grind)
    unfold tableMost; grind
  have most : ∀ i ∈ l, ∀ e, Known (w.k.oct a) h i (mid0 (freq (w.k.oct a) i) (origin i) t b) e →
      ab (amp (w.k.oct a) i * (1055 / 1000 * e)) ≤ amp (w.k.oct a) i * (1055 / 1000 * ((rowMost (w.k.oct a) h i : Rat) / 100000)) := by
    intro i hi e h1
    have e0 := h1.1; have e1 := h1.2.1
    rw [ab_mul_nonneg (pos i hi), ab_of_nonneg (show 0 ≤ 1055 / 1000 * e by grind)]
    exact Rat.mul_le_mul_of_nonneg_left (by grind) (pos i hi)
  have key := sumOver_some (P := fun i e => Known (w.k.oct a) h i (mid0 (freq (w.k.oct a) i) (origin i) t b) e) (X := fun i e => amp (w.k.oct a) i * (1055 / 1000 * e)) (mm := fun i => amp (w.k.oct a) i * (1055 / 1000 * ((rowMost (w.k.oct a) h i : Rat) / 100000))) hf.tableMost m0 hl
    (fun i hi v hv => by
      obtain ⟨e, h1, h2⟩ := off_term (hf.octave i hi) ht hb (ho i) hv
      exact ⟨e, h1, h2, most i hi e h1⟩) (fun i hi => ?_) ?_ hr
  · obtain ⟨e, h1, h2⟩ := key
    refine ⟨e, h1, h2, ?_⟩
    have b1 := Rat.le_trans (ab_lsum (fun i => amp (w.k.oct a) i * (1055 / 1000 * e i)) l) (lsum_le fun i hi => most i hi (e i) (h1 i hi))
    have b2 := ab_add (lsum (fun i => amp (w.k.oct a) i * (1055 / 1000 * e i)) l) (r - lsum (fun i => amp (w.k.oct a) i * (1055 / 1000 * e i)) l)
    rw [show ∀ x y : Rat, x + (y - x) = y from fun x y => by grind] at b2
    have := hf.table; unfold tableOff at this; unfold tableMost at *; grind
  · have a1 := Rat.mul_nonneg (pos i hi) (r0 i)
    have a2 := Rat.mul_nonneg (Rat.le_of_lt u_pos) (Rat.mul_nonneg a1 (show (0 : Rat) ≤ 1055 / 100000000 by decide +kernel))
    have a3 := Rat.mul_nonneg a1 sp; have a4 := Rat.mul_nonneg (r0 i) sp
    unfold offOff; dsimp only; grind
  · have := hf.table; unfold tableOff at this; unfold tableMost at *; grind

/-- one octave: the polynomial through its nodes, and the noise where the cell is -/
theorem octave_poly {o : Nat → Pitch} {p : Perlin} {i b b' : Nat} {ex ez : Rat} (hf : OctaveFits o h i) (h1 : Known o h i (mid0 (freq o i) p.a tx b) ex) (h2 : Known o h i (mid0 (freq o i) p.c tz b') ez)
    {x z T T' e : Rat} (hx : ab x ≤ 2) (hz : ab z ≤ 2) (hT : ab (x - T) ≤ e) (hT' : ab (z - T') ≤ e) :
    ab (through2 (fun j k => p.field.at (mid0 (freq o i) p.a tx b + nodeStep o h i * ((k : Rat) - 2)) p.b (mid0 (freq o i) p.c tz b' + nodeStep o h i * ((j : Rat) - 2))) (4 / h * x) (4 / h * z) -
      p.field.at (mid0 (freq o i) p.a tx b + 4 * freq o i * T) p.b (mid0 (freq o i) p.c tz b' + 4 * freq o i * T')) ≤ 1055 / 1000 * ex + 1055 / 1000 * ez + 13 / 2 * (4 * freq o i * e + 2 * u2) := by
  obtain ⟨e0, e1, g, g0, g1, G⟩ := h1
  obtain ⟨d0, d1, k, k0, k1, K⟩ := h2
  have s := hf.step_le
  have hh := hf.node
  have scale : ∀ {y : Rat}, ab y ≤ 2 → ab (4 / h * y) ≤ (8 / h : Nat) ∧ ab (4 / h * y) ≤ 2 := by
    intro y hy
    rcases hh with rfl | rfl
    · have e : (4 : Rat) / (4 : Nat) = 1 := by decide +kernel
      rw [e, Rat.one_mul]; exact ⟨hy, hy⟩
    · have e : (4 : Rat) / (8 : Nat) = 1 / 2 := by decide +kernel
      rw [e, ab_mul_nonneg (by decide +kernel)]; exact ⟨by show _ ≤ (1 : Rat); grind, by grind⟩
  have F := field_fit p.field_two (Y := p.b) g0 g1 k0 k1 s.1 (show nodeStep o h i ≤ 3 / 8 by grind) (scale hx).2 (scale hz).2 (G _ (scale hx).1) (K _ (scale hz).1)
  have small : (rowMost o h i : Rat) ≤ 10830 := by have : ((rowMost o h i : Nat) : Rat) ≤ (10830 : Nat) := by exact_mod_cast hf.most
                                                   exact this
  have e1 : ex ≤ 1083 / 10000 := by grind
  have d1 : ez ≤ 1083 / 10000 := by grind
  have prod : ex * ez ≤ 55 / 1000 * ex + 55 / 1000 * ez := by
    have := Rat.mul_le_mul_of_nonneg_left d1 e0; have := Rat.mul_le_mul_of_nonneg_right e1 d0; grind
  -- the places
  have place : ∀ {y T m : Rat}, ab y ≤ 2 → ab (y - T) ≤ e → ab (m + nodeStep o h i * (4 / h * y) - (m + 4 * freq o i * T)) ≤ 4 * freq o i * e + 2 * u2 := by
    intro y T m hy hT
    have a1 : ab (4 * freq o i * (y - T)) ≤ 4 * freq o i * e := by
      have := hf.f0; rw [ab_mul_nonneg (by grind)]; exact Rat.mul_le_mul_of_nonneg_left hT (by grind)
    have a2 : ab ((nodeStep o h i - freq o i * h) * (4 / h * y)) ≤ u2 * 2 := ab_mul_le (by rw [ab_sub_comm]; exact hf.step) (scale hy).2
    have a3 := ab_add (4 * freq o i * (y - T)) ((nodeStep o h i - freq o i * h) * (4 / h * y))
    have a4 : freq o i * h * (4 / h * y) = 4 * freq o i * y := by
      have : (h : Rat) * (4 / h) = 4 := by rcases hh with rfl | rfl <;> decide +kernel
      rw [show freq o i * h * (4 / h * y) = freq o i * (h * (4 / h)) * y by grind, this]; grind
    rw [show 4 * freq o i * (y - T) + (nodeStep o h i - freq o i * h) * (4 / h * y) = m + nodeStep o h i * (4 / h * y) - (m + 4 * freq o i * T) + (4 * freq o i * y - freq o i * h * (4 / h * y)) by grind,
      a4, show 4 * freq o i * y - 4 * freq o i * y = 0 by grind, Rat.add_zero] at a3
    grind
  have S := field_slope p.field_two (Y := p.b) (place (m := mid0 (freq o i) p.a tx b) hx hT) (place (m := mid0 (freq o i) p.c tz b') hz hT')
  have := ab_via (through2 (fun j k => p.field.at (mid0 (freq o i) p.a tx b + nodeStep o h i * ((k : Rat) - 2)) p.b (mid0 (freq o i) p.c tz b' + nodeStep o h i * ((j : Rat) - 2))) (4 / h * x) (4 / h * z))
    (p.field.at (mid0 (freq o i) p.a tx b + nodeStep o h i * (4 / h * x)) p.b (mid0 (freq o i) p.c tz b' + nodeStep o h i * (4 / h * z)))
    (p.field.at (mid0 (freq o i) p.a tx b + 4 * freq o i * T) p.b (mid0 (freq o i) p.c tz b' + 4 * freq o i * T'))
  rw [ab_sub_comm] at F
  grind

/-- **A block's polynomial for a part of the octaves**, for a cell whose place in the block is `tu tv`, and `S` and `S'` its shift -/
theorem block_poly_off (hw : w.Ok) (hf : PartFits (w.k.oct a) h l) (hl : l.Nodup) (hx : Close tx) (hz : Close tz) (hbx : bx < 8) (hbz : bz < 8) {g c : Nat → Nat → Rat} {ex ez : Rat}
    (hg : w.nodes5 all a h l tx tz bx bz g) (hc : fitCo all (4 / h) g c) (hex : w.offSum all a h l (fun i => (w.oct a i).a) tx bx ex) (hez : w.offSum all a h l (fun i => (w.oct a i).c) tz bz ez) :
    ∃ C, (∀ q < 5, ∀ k < 5, (partEst (w.k.oct a) h l q k).Of (c q k) (C q k)) ∧ ∀ (i j : Nat) (S S' tu tv e : Rat), ab tu ≤ 2 → ab tv ≤ 2 → ab (tu - (i - 7 / 2 + S) / 4) ≤ e → ab (tv - (j - 7 / 2 + S') / 4) ≤ e →
      ab (powers C tu tv - w.some a l (((64 * tx + (8 * bx + i : Nat) : Int) : Rat) + S) (((64 * tz + (8 * bz + j : Nat) : Int) : Rat) + S')) ≤ ex + ez + partOff (w.k.oct a) h l e := by
  have N := nodes_near hw hf hx hz hbx hbz hg
  have pos : ∀ i ∈ l, 0 ≤ amp (w.k.oct a) i := fun i hi => Rat.le_of_lt (hf.octave i hi).scale.pos
  have hq : (4 : Rat) / h = 1 / 2 ∨ (4 : Rat) / h = 1 := by rcases hf.dist with h | h <;> rw [h] <;> decide +kernel
  have hR : 8 / h = 1 ∨ 8 / h = 2 := by rcases hf.dist with h | h <;> rw [h] <;> decide
  have hR2 : ((8 / h : Nat) : Rat) = 4 / h * 2 := by rcases hf.dist with h | h <;> rw [h] <;> decide +kernel
  obtain ⟨C, hC, P⟩ := fit_off hq (nodes_flat hw hf hx hz hbx hbz hg) hf.fit hc
  obtain ⟨dx, kx, sx, _⟩ := table_sum hf hl hx hbx (fun i => (hw.oct a i).a) hex
  obtain ⟨dz, kz, sz, _⟩ := table_sum hf hl hz hbz (fun i => (hw.oct a i).c) hez
  refine ⟨C, hC, fun i j S S' x z e hu hv hS hS' => ?_⟩
  have qp : 0 ≤ (4 : Rat) / h := by rcases hq with h | h <;> rw [h] <;> decide +kernel
  have sc : ∀ {y : Rat}, ab y ≤ 2 → ab (4 / h * y) ≤ (8 / h : Nat) := fun hy => by rw [hR2, ab_mul_nonneg qp]; exact Rat.mul_le_mul_of_nonneg_left hy qp
  have p1 := P x z hu hv
  have p2 := through2_near hR (fun j hj k hk => (N j hj k hk).1) (sc hu) (sc hv)
  have e3 : through2 (w.node a h l tx tz bx bz) (4 / h * x) (4 / h * z) = lsum (fun i => amp (w.k.oct a) i * through2 (fun j k => (w.oct a i).field.at (mid0 (freq (w.k.oct a) i) (w.oct a i).a tx bx +
      nodeStep (w.k.oct a) h i * ((k : Rat) - 2)) (w.oct a i).b (mid0 (freq (w.k.oct a) i) (w.oct a i).c tz bz + nodeStep (w.k.oct a) h i * ((j : Rat) - 2))) (4 / h * x) (4 / h * z)) l := by
    unfold World.node
    rw [through2_lsum]
    exact lsum_congr fun i _ => through2_mul _ _ _ _
  have p4 : ab (through2 (w.node a h l tx tz bx bz) (4 / h * x) (4 / h * z) - w.some a l (((64 * tx + (8 * bx + i : Nat) : Int) : Rat) + S) (((64 * tz + (8 * bz + j : Nat) : Int) : Rat) + S')) ≤
      lsum (fun i => amp (w.k.oct a) i * (1055 / 1000 * dx i) + amp (w.k.oct a) i * (1055 / 1000 * dz i) + amp (w.k.oct a) i * (13 / 2 * (4 * freq (w.k.oct a) i * e + 2 * u2))) l := by
    rw [e3]; unfold World.some
    refine lsum_near fun o ho => ?_
    have q := amp_near (pos o ho) (octave_poly (p := w.oct a o) (hf.octave o ho) (kx o ho) (kz o ho) hu hv hS hS')
    unfold Perlin.exact
    rw [← cell_place, ← cell_place]
    refine Rat.le_trans q ?_
    rw [Rat.mul_add, Rat.mul_add]; exact Rat.le_refl
  rw [lsum_add, lsum_add] at p4
  have v1 := ab_via (powers C x z) (through2 g (4 / h * x) (4 / h * z)) (through2 (w.node a h l tx tz bx bz) (4 / h * x) (4 / h * z))
  have v2 := ab_via (powers C x z) (through2 (w.node a h l tx tz bx bz) (4 / h * x) (4 / h * z))
    (w.some a l (((64 * tx + (8 * bx + i : Nat) : Int) : Rat) + S) (((64 * tz + (8 * bz + j : Nat) : Int) : Rat) + S'))
  have t1 := ab_le.1 sx; have t2 := ab_le.1 sz
  unfold partOff
  clear sx sz e3 hex hez hg hc N P hC kx kz
  grind
end

end MeasureProof
