import MeasureProof.Enough

/-! # No array is read or written past its end

`fit_nodes`, `add_shift` and `add_cells` gather the lattice points around some places first, in arrays of a fixed size: `LINES` = 8, `MOST` = 19 and `MOST` = 24 in C. What is
proven here is that they are large enough, that every place is between two of the lattice points that were gathered, and that the places of a vector in `add_shift` need
no more lattice points than there are lanes. -/

namespace MeasureProof

section
variable {m : Type → Type} [Monad m] (A : Arith m)

/-- place `i` in `split`, `x0` is the first one -/
def placeFrom (x0 s : Rat) (i : Nat) : m Rat := do A.add2 x0 (← A.mul2 i s)

/-- `r[0]` and `r[2]` in `add_cells`: the first lattice point is the whole number before it. (`onLattice` starts like that) -/
def lowEnd (f4 x0 lo : Rat) : m Rat := do A.add2 (← A.mul2 lo f4) (← A.sub2 x0 (1 / 1000))
/-- `r[1]` and `r[3]` -/
def highEnd (f4 x0 hi : Rat) : m Rat := do A.add2 (← A.mul2 hi f4) (← A.add2 x0 (1 / 1000))
/-- `x` and `z` before `ix` and `iz` are taken away, for the first lattice point `g` -/
def fromFirst (f4 x0 tu : Rat) (g : Int) : m Rat := do A.add (← A.float (← A.sub2 x0 g)) (← A.mul tu f4)
end

/-- the places of cells and nodes are made like that -/
theorem splitAt_place {start f origin x : Rat} {i : Nat} (h : splitAt all start f origin i x) : ∃ x0, placeFrom all x0 f i x := by
  obtain ⟨p, _, x0, _, h⟩ := h; exact ⟨x0, h⟩
theorem nodeAt_place {start h f origin x : Rat} {i : Nat} (h1 : nodeAt all start h f origin i x) : ∃ x0, placeFrom all x0 (h * f) i x := by
  obtain ⟨p, _, x0, _, h⟩ := h1; exact ⟨x0, h⟩
/-- and the lattice cell of a cell in `add_cells` -/
theorem onLattice_first {f4 x0 lo tu : Rat} {r : Int × Rat} (h : onLattice all f4 x0 lo tu r) : ∃ g x, lowEnd all f4 x0 lo g ∧ fromFirst all f4 x0 tu g.floor x ∧ r.1 = g.floor + trunc x := by
  obtain ⟨a, h1, b, h2, g, h3, c, h5, fx, h6, p, h7, x, h8, dx, _, rfl⟩ := h
  exact ⟨g, x, ⟨a, h1, b, h2, h3⟩, ⟨c, h5, fx, h6, p, h7, h8⟩, rfl⟩

/-- **How many lattice points are between two places**, `s` lattice cells from one to the next -/
theorem places_reach {x0 s x y : Rat} {i j n : Nat} (hij : i < j) (hj : j < 64) (h0 : ab x0 ≤ 20000000) (s0 : 1 / 1000000 ≤ s) (s1 : s ≤ 1)
    (hx : placeFrom all x0 s i x) (hy : placeFrom all x0 s j y) (hn : ((j - i : Nat) : Rat) * s + 1 / 1000 ≤ n) : x.floor ≤ y.floor ∧ y.floor ≤ x.floor + n := by
  have near : ∀ {i : Nat} {x : Rat}, i < 64 → placeFrom all x0 s i x → ab (x - (x0 + i * s)) ≤ 1 / 100000000 := by
    intro i x hi ⟨p, h1, h2⟩
    have i0 : (0 : Rat) ≤ i := by exact_mod_cast Nat.zero_le i
    have i1 : (i : Rat) ≤ 63 := by exact_mod_cast (by omega : i ≤ 63)
    have a1 : ab (i * s) ≤ 63 := by
      rw [ab_of_nonneg (Rat.mul_nonneg i0 (by grind))]
      have := mul_le i0 (show (0 : Rat) ≤ 1 by decide +kernel) i1 s1; grind
    have e1 := near2 h1.1 a1
    have t1 : ((63 : Rat) + 1) * u2 ≤ 1 / 1000000000 := by decide +kernel
    have b1 : ab (x0 + p) ≤ 20000064 := by
      have := ab_add x0 p; have := ab_add (i * s) (p - i * s); rw [show i * s + (p - i * s) = p by grind] at this; grind
    have e2 := near2 h2.1 b1
    have t2 : ((20000064 : Rat) + 1) * u2 ≤ 1 / 200000000 := by decide +kernel
    have := ab_via x (x0 + p) (x0 + i * s); rw [show x0 + p - (x0 + i * s) = p - i * s by grind] at this; grind
  have nx := ab_le.1 (near (by omega) hx); have ny := ab_le.1 (near hj hy)
  have e : ((j - i : Nat) : Rat) = j - i := by
    have : ((j - i + i : Nat) : Rat) = j := by rw [Nat.sub_add_cancel (by omega)]
    push_cast at this; grind
  have d1 : (1 : Rat) ≤ ((j - i : Nat) : Rat) := by exact_mod_cast (by omega : 1 ≤ j - i)
  have d2 := Rat.mul_le_mul_of_nonneg_right d1 (show 0 ≤ s by grind)
  rw [e] at hn d2
  have fx := Rat.lt_floor (x := x); have fy := Rat.floor_le y
  constructor
  · exact Rat.floor_monotone (by grind)
  · have : ((y.floor : Int) : Rat) < ((x.floor + n + 1 : Int) : Rat) := by push_cast; grind
    have : y.floor < x.floor + n + 1 := by exact_mod_cast this
    omega

/-- **The lattice points of `add_cells`**: from the whole number before `g` on there are `w` of them, at most 24. A cell is in one of the lattice cells between them -/
theorem cells_reach {f4 x0 lo hi tu g e x : Rat} (f0 : 0 ≤ f4) (f1 : f4 ≤ 21 / 10) (h0 : ab x0 ≤ 20000000) (hlo : ab lo ≤ 4) (hhi : ab hi ≤ 4) (h1 : lo ≤ tu) (h2 : tu ≤ hi)
    (hg : lowEnd all f4 x0 lo g) (he : highEnd all f4 x0 hi e) (hx : fromFirst all f4 x0 tu g.floor x) :
    0 ≤ trunc x ∧ trunc x + 1 < e.floor - g.floor + 2 ∧ e.floor - g.floor + 2 ≤ 24 := by
  obtain ⟨a, a1, b, b1, hg⟩ := hg
  obtain ⟨c, c1, d, d1, he⟩ := he
  obtain ⟨q, q1, fx, h6, p, h7, h8⟩ := hx
  have ht : ab tu ≤ 4 := by rw [ab_le] at *; constructor <;> grind
  have prod : ∀ {t : Rat}, ab t ≤ 4 → ab (t * f4) ≤ 84 / 10 := fun h => by
    rw [ab_mul, ab_of_nonneg f0]; have := mul_le (ab_nonneg _) (show (0 : Rat) ≤ 21 / 10 by decide +kernel) h f1; grind
  have k : ab (1 / 1000 : Rat) = 1 / 1000 := by decide +kernel
  have t1 : ((84 / 10 : Rat) + 1) * u2 ≤ 1 / 1000000000 := by decide +kernel
  have t2 : ((20000001 : Rat) + 1) * u2 ≤ 1 / 100000000 := by decide +kernel
  have t3 : ((20000020 : Rat) + 1) * u2 ≤ 1 / 100000000 := by decide +kernel
  -- the two ends
  have ends : ∀ {t r s v z : Rat}, ab t ≤ 4 → ab s = 1 / 1000 → Rounds2 (t * f4) r → Rounds2 (x0 + s) v → Rounds2 (r + v) z → ab (z - (t * f4 + x0 + s)) ≤ 1 / 10000000 := by
    intro t r s v z ht hs h1 h2 h3
    have up : ∀ {x y X e : Rat}, ab x ≤ X → ab (y - x) ≤ e → ab y ≤ X + e := fun {x y X e} h k => by
      have := ab_add x (y - x); rw [show x + (y - x) = y by grind] at this; grind
    have e1 := near2 h1 (prod ht)
    have b2 : ab (x0 + s) ≤ 20000001 := by have := ab_add x0 s; rw [hs] at this; grind
    have e2 := near2 h2 b2
    have b1 := up (prod ht) e1; have b3 := up b2 e2
    have b4 : ab (r + v) ≤ 20000020 := by have := ab_add r v; grind
    have e3 := near2 h3 b4
    have v1 := ab_via z (r + v) (t * f4 + x0 + s); have v2 := ab_add (r - t * f4) (v - (x0 + s))
    rw [show r - t * f4 + (v - (x0 + s)) = r + v - (t * f4 + x0 + s) by grind] at v2
    generalize ab (z - (t * f4 + x0 + s)) = Z at *; generalize ab (r + v - (t * f4 + x0 + s)) = Y at *
    clear b1 b2 b3 b4 h1 h2 h3
    grind
  have G := ab_le.1 (ends (s := -(1 / 1000)) hlo (by rw [ab_neg, k]) a1.1 (by rw [← Rat.sub_eq_add_neg]; exact b1) hg.1)
  have E := ab_le.1 (ends (s := 1 / 1000) hhi k c1.1 d1.1 he.1)
  have lt := Rat.mul_le_mul_of_nonneg_right h1 f0; have th := Rat.mul_le_mul_of_nonneg_right h2 f0
  have pl := ab_le.1 (prod hlo); have ph := ab_le.1 (prod hhi); have pt := ab_le.1 (prod ht)
  have fg := Rat.floor_le g; have fg' := Rat.lt_floor (x := g)
  have fe := Rat.floor_le e; have fe' := Rat.lt_floor (x := e)
  -- the cell
  have q0 : ab (x0 - g.floor) ≤ 10 := by rw [ab_le]; constructor <;> grind
  have e4 := near2 q1 q0
  have t4 : ((10 : Rat) + 1) * u2 ≤ 1 / 1000000 := by decide +kernel
  have q2 : ab q ≤ 11 := by have := ab_add (x0 - g.floor) (q - (x0 - g.floor)); rw [show x0 - g.floor + (q - (x0 - g.floor)) = q by grind] at this; grind
  have e5 := h6.1.part (by grind)
  have e6 := near_of_exact h7 (by have := prod ht; grind)
  have m5 := Rat.mul_le_mul_of_nonneg_left q2 (Rat.le_of_lt u_pos); have m6 := Rat.mul_le_mul_of_nonneg_left (prod ht) (Rat.le_of_lt u_pos)
  have t5 : u * 11 + speck ≤ 1 / 1000000 := by decide +kernel
  have t6 : u * (84 / 10) + speck ≤ 1 / 1000000 := by decide +kernel
  have q3 : ab (fx + p) ≤ 20 := by
    have := ab_add q (fx - q); rw [show q + (fx - q) = fx by grind] at this
    have := ab_add (tu * f4) (p - tu * f4); rw [show tu * f4 + (p - tu * f4) = p by grind] at this
    have := prod ht; have := ab_add fx p; grind
  have e7 := h8.near.part (by grind)
  have m7 := Rat.mul_le_mul_of_nonneg_left q3 (Rat.le_of_lt u_pos)
  have t7 : u * 20 + speck ≤ 1 / 500000 := by decide +kernel
  have X : ab (x - (x0 - g.floor + tu * f4)) ≤ 1 / 100000 := by
    have := ab_via x (fx + p) (x0 - g.floor + tu * f4); have := ab_add (fx - q + (q - (x0 - g.floor))) (p - tu * f4); have := ab_add (fx - q) (q - (x0 - g.floor))
    rw [show fx - q + (q - (x0 - g.floor)) + (p - tu * f4) = fx + p - (x0 - g.floor + tu * f4) by grind] at *; grind
  have X := ab_le.1 X
  have x1 : 0 ≤ x := by grind
  have tr : trunc x = x.floor := by unfold trunc; exact ite_eq_left x1
  have fl := Rat.floor_le x
  rw [tr]
  refine ⟨Rat.le_floor_iff.2 (by simpa using x1), ?_, ?_⟩
  · have : ((x.floor : Int) : Rat) < ((e.floor - g.floor + 1 : Int) : Rat) := by push_cast; grind
    have : x.floor < e.floor - g.floor + 1 := by exact_mod_cast this
    omega
  · have : ((e.floor - g.floor : Int) : Rat) < ((22 : Int) : Rat) := by push_cast; grind
    have : e.floor - g.floor < 22 := by exact_mod_cast this
    omega

/-! ## The numbers in C -/

/-- how far the places are apart on the lattices: the cells in `add_shift` and `add_cells`, and the nodes in `fit_nodes` -/
theorem shift_spaced : ∀ lb < 2, ∀ i < 2 * (consts lb).ns, 1 / 1000000 ≤ freq (consts lb).shift i ∧ freq (consts lb).shift i ≤ 51 / 100 := by decide +kernel
theorem cells_spaced : ∀ lb < 2, ∀ a < 5, ∀ i < 2 * (consts lb).n a, 0 ≤ freq ((consts lb).oct a) i ∧ freq ((consts lb).oct a) i ≤ 51 / 100 := by decide +kernel
theorem coarse_spaced : ∀ lb < 2, ∀ a < 5, ∀ i < (consts lb).coarse a, 1 / 1000000 ≤ (consts lb).h a * freq ((consts lb).oct a) i ∧ (consts lb).h a * freq ((consts lb).oct a) i ≤ 255 / 1000 := by decide +kernel
theorem fine_spaced : ∀ lb < 2, ∀ a < 5, ∀ i < (consts lb).end a, (consts lb).coarse a ≤ i → 1 / 1000000 ≤ 4 * freq ((consts lb).oct a) i ∧ 4 * freq ((consts lb).oct a) i ≤ 255 / 1000 := by decide +kernel

section
variable {x0 s x y : Rat} {i j : Nat}

/-- **`add_shift`**: two places in a vector of `n` lanes are at most `n - 2` lattice points apart, so the lattice point after the second one is still in the vector from the
first one on (`q1` in `pick`) -/
theorem shift_vector (h0 : ab x0 ≤ 20000000) (s0 : 1 / 1000000 ≤ s) (s1 : s ≤ 51 / 100) (hx : placeFrom all x0 s i x) (hy : placeFrom all x0 s j y) {n : Nat} (hn : n = 4 ∨ n = 8) (hij : i < j) (hj : j < 64) (hv : j - i < n) :
    0 ≤ y.floor - x.floor ∧ y.floor - x.floor + 1 < n := by
  have d : ((j - i : Nat) : Rat) ≤ ((n - 1 : Nat) : Rat) := by exact_mod_cast (by omega : j - i ≤ n - 1)
  have := mul_le (by exact_mod_cast Nat.zero_le _) (show (0 : Rat) ≤ 51 / 100 by decide +kernel) d s1
  rcases hn with rfl | rfl
  · rw [show ((4 - 1 : Nat) : Rat) = 3 from rfl] at this
    have := places_reach hij hj h0 s0 (by grind) hx hy (n := 2) (by rw [show ((2 : Nat) : Rat) = 2 from rfl]; grind); omega
  · rw [show ((8 - 1 : Nat) : Rat) = 7 from rfl] at this
    have := places_reach hij hj h0 s0 (by grind) hx hy (n := 4) (by rw [show ((4 : Nat) : Rat) = 4 from rfl]; grind); omega

/-- **`add_shift`**: the 32 rows of a quarter of a tile need `last - first + 1` lattice lines, which is less than `MOST` = 19 -/
theorem shift_rows (h0 : ab x0 ≤ 20000000) (s0 : 1 / 1000000 ≤ s) (s1 : s ≤ 51 / 100) (hx : placeFrom all x0 s i x) (hy : placeFrom all x0 s j y) (hij : i < j) (hj : j < 64) (hv : j - i < 32) :
    0 ≤ y.floor - x.floor ∧ (y.floor + 1) - x.floor + 1 < 19 := by
  have d : ((j - i : Nat) : Rat) ≤ 31 := by exact_mod_cast (by omega : j - i ≤ 31)
  have := mul_le (by exact_mod_cast Nat.zero_le _) (show (0 : Rat) ≤ 51 / 100 by decide +kernel) d s1
  have := places_reach hij hj h0 s0 (by grind) hx hy (n := 16) (by rw [show ((16 : Nat) : Rat) = 16 from rfl]; grind); omega

/-- **`fit_nodes`**: the 24 nodes of a row need at most `LINES` = 8 lattice points -/
theorem node_lines (h0 : ab x0 ≤ 20000000) (s0 : 1 / 1000000 ≤ s) (s1 : s ≤ 255 / 1000) (hx : placeFrom all x0 s i x) (hy : placeFrom all x0 s j y) (hij : i < j) (hj : j < 24) :
    0 ≤ y.floor - x.floor ∧ y.floor - x.floor + 2 ≤ 8 := by
  have d : ((j - i : Nat) : Rat) ≤ 23 := by exact_mod_cast (by omega : j - i ≤ 23)
  have := mul_le (by exact_mod_cast Nat.zero_le _) (show (0 : Rat) ≤ 255 / 1000 by decide +kernel) d s1
  have := places_reach hij (by omega) h0 s0 (by grind) hx hy (n := 6) (by rw [show ((6 : Nat) : Rat) = 6 from rfl]; grind); omega
end

/-! ## For a tile -/

/-- the first place in `split`: `x0` in `splitAt` and `nodeAt` -/
theorem start_small {start f origin p x0 : Rat} (hs : ab start ≤ 17000000) (f0 : 0 ≤ f) (f1 : f ≤ 51 / 100) (ho : 0 ≤ origin ∧ origin ≤ 256) (h1 : all.mul2 start f p) (h2 : all.add2 p origin x0) : ab x0 ≤ 20000000 := by
  have a1 : ab (start * f) ≤ 8670000 := by
    rw [ab_mul, ab_of_nonneg f0]; have := mul_le (ab_nonneg _) (show (0 : Rat) ≤ 51 / 100 by decide +kernel) hs f1; grind
  have e1 := near2 h1.1 a1
  have t1 : ((8670000 : Rat) + 1) * u2 ≤ 1 := by decide +kernel
  have b1 : ab (p + origin) ≤ 8670257 := by
    have := ab_add (start * f) (p - start * f); rw [show start * f + (p - start * f) = p by grind] at this
    have := ab_add p origin; rw [ab_of_nonneg ho.1] at this; grind
  have e2 := near2 h2.1 b1
  have t2 : ((8670257 : Rat) + 1) * u2 ≤ 1 := by decide +kernel
  have := ab_add (p + origin) (x0 - (p + origin)); rw [show p + origin + (x0 - (p + origin)) = x0 by grind] at this; grind

/-- **No octave in `add_cells` goes past the end of `nd`**, along x and along z, for the cells of a block and any others of the tile that are the lowest and the highest ones -/
theorem add_cells_fits {w : World} {lb : Nat} (hb : lb < 2) (hk : w.k = consts lb) (hw : w.Ok) {tx tz : Int} (hx : Close tx) (hz : Close tz) {tu tv : Cell → Rat} (hp : w.Placed tx tz tu tv)
    {a o : Nat} (ha : a < 5) (hi : o < 2 * w.k.n a) {c d d' : Cell} (hc : c.InTile) (hd : d.InTile) (hd' : d'.InTile) {f4 x0 g e x : Rat} (h4 : all.float (4 * freq (w.k.oct a) o) f4) :
    (middle all (tile0 tx) (freq (w.k.oct a) o) (w.oct a o).a (c.1 / 8) x0 → tu d ≤ tu c → tu c ≤ tu d' → lowEnd all f4 x0 (tu d) g → highEnd all f4 x0 (tu d') e → fromFirst all f4 x0 (tu c) g.floor x →
      0 ≤ trunc x ∧ trunc x + 1 < e.floor - g.floor + 2 ∧ e.floor - g.floor + 2 ≤ 24) ∧
    (middle all (tile0 tz) (freq (w.k.oct a) o) (w.oct a o).c (c.2 / 8) x0 → tv d ≤ tv c → tv c ≤ tv d' → lowEnd all f4 x0 (tv d) g → highEnd all f4 x0 (tv d') e → fromFirst all f4 x0 (tv c) g.floor x →
      0 ≤ trunc x ∧ trunc x + 1 < e.floor - g.floor + 2 ∧ e.floor - g.floor + 2 ≤ 24) := by
  have hr := ready hb hk hw hx hz hp
  have P := fun (d : Cell) (hd : d.InTile) => placed_off hr.ok hr.lines hr.block hr.x hr.z hr.placed hd
  have f := cells_spaced lb hb a ha o (hk ▸ hi)
  rw [← hk] at f
  have k4 := h4.1.part (by rw [ab_of_nonneg (by grind)]; grind)
  rw [ab_of_nonneg (show 0 ≤ 4 * freq (w.k.oct a) o by grind)] at k4
  have t4 : u * (204 / 100) + speck ≤ 1 / 100 := by decide +kernel
  have m4 := Rat.mul_le_mul_of_nonneg_left (show 4 * freq (w.k.oct a) o ≤ 204 / 100 by grind) (Rat.le_of_lt u_pos)
  have k5 := ab_le.1 k4
  have f0 : 0 ≤ f4 := h4.2.1 (by grind)
  have f1 : f4 ≤ 21 / 10 := by grind
  have r : reach * (51 / 100) + 260 ≤ 20000000 := by decide +kernel
  have rf := Rat.mul_le_mul_of_nonneg_left f.2 (show 0 ≤ reach by decide +kernel)
  constructor
  · intro hm h1 h2 h3 h5 h6
    have m := (middle_off f.1 (by grind) (by have := hc.1; omega) hx (by decide +kernel) (hw.oct a o).a hm).2
    exact cells_reach f0 f1 (by grind) (Rat.le_trans (P d hd).1.abs hr.block) (Rat.le_trans (P d' hd').1.abs hr.block) h1 h2 h3 h5 h6
  · intro hm h1 h2 h3 h5 h6
    have m := (middle_off f.1 (by grind) (by have := hc.2; omega) hz (by decide +kernel) (hw.oct a o).c hm).2
    exact cells_reach f0 f1 (by grind) (Rat.le_trans (P d hd).2.abs hr.block) (Rat.le_trans (P d' hd').2.abs hr.block) h1 h2 h3 h5 h6

end MeasureProof
