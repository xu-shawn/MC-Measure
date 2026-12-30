import MeasureProof.World

/-! # The shift in tile.c

`add_shift` makes the same noise as cubiomes in another way, and `place` turns it into where a cell is in its block. `shift_off` says how far that can be
from the exact shift. -/

namespace MeasureProof

section
variable {m : Type → Type} [Monad m] (A : Arith m)

/-- the sums of the planes of the four lattice points around a place, from `planes` in fast.c. `G` is the noise's field with its height in the middle,
`y` the height -/
def nodes (amp y : Rat) (G : Field) (i k : Int) : m (Nat → Nat → Flat) := do
  let d ← A.frac2 y y.floor
  let n := fun p q : Nat => do addFlat A (← planeLow A amp d (G (i + p) y.floor (k + q))) (← planeHigh A amp d (G (i + p) (y.floor + 1) (k + q)))
  let a ← n 0 0
  let b ← n 1 0
  let c ← n 0 1
  let e ← n 1 1
  return fun p q => if q = 0 then (if p = 0 then a else b) else (if p = 0 then c else e)

/-- `x` in `split`, for place `i` of the ones that start at `start` cells -/
def splitAt (start f origin : Rat) (i : Nat) : m Rat := do
  let x0 ← A.add2 (← A.mul2 start f) origin
  A.add2 x0 (← A.mul2 i f)

/-- the four products of a noise with factors, for the place `x z` on its lattice -/
def products (amp y : Rat) (G : Field) (x z : Rat) : m (Rat × Rat × Rat × Rat) := do
  fourProducts A (← nodes A amp y G x.floor z.floor) (← fromCell A x) (← fromCell A z)

/-- one octave in `add_shift`, as the four products that are added to `r` and `t`. `run` is where the cell is along the lines, cell `i` of the tile that
starts at `run0`, and `j` and `line0` are for the direction across them -/
def shiftProducts (amp f y : Rat) (G : Field) (orun oline run0 line0 : Rat) (i j : Nat) : m (Rat × Rat × Rat × Rat) := do
  let x ← splitAt A run0 f orun i
  let z ← splitAt A line0 f oline j
  products A amp y G x z

/-- `add_shift` for a cell: `r` gets the first and the third product of every octave, and `t` the others -/
def addShift (o : Nat → Pitch) (n : Nat) (y orun oline : Nat → Rat) (G : Nat → Field) (run0 line0 : Rat) (i j : Nat) : m Rat := do
  let (r, t) ← loop (2 * n) (0, 0) fun k (r, t) => do
    let p ← shiftProducts A (amp o k) (freq o k) (y k) (G k) (orun k) (oline k) run0 line0 i j
    let r ← A.add r p.1
    let t ← A.add t p.2.1
    let r ← A.add r p.2.2.1
    let t ← A.add t p.2.2.2
    return (r, t)
  A.add r t

/-- `s->tu` for a cell that is at `i` of the 8 in its block, from `s->su` -/
def inBlock (i : Nat) (su : Rat) : m Rat := do A.add (← A.mul (i - 7 / 2) (1 / 4)) (← A.mul su (1 / 4))
end

/-! ## One lattice cell -/

theorem nodes_off {s y : Rat} (hs : Scale s) {G : Field} (hG : G.Two) {i k : Int} {n : Nat → Nat → Flat} (h : nodes all s y G i k n) :
    ∃ d, 0 ≤ d ∧ d ≤ 1 ∧ ab (d - (y - y.floor)) ≤ 2 * u2 ∧ ∀ p < 2, ∀ q < 2, Node s d (corners G i y.floor k p 0 q) (corners G i y.floor k p 1 q) (n p q) := by
  obtain ⟨d, ⟨h1, h2⟩, a, ha, b, hb, c, hc, e, he, rfl⟩ := h
  have f := frac_le y
  have d0 := h2.1 f.1; have d1 := h2.2 f.2
  refine ⟨d, d0, d1, by have := near2 h1 (b := 1) (by rw [ab_of_nonneg f.1]; exact f.2); grind, fun p hp q hq => ?_⟩
  have z : ∀ a : Int, a + ((0 : Nat) : Int) = a := fun a => by omega
  have key : ∀ {p q : Nat} {n : Flat}, (∃ r, planeLow all s d (G (i + p) y.floor (k + q)) r ∧ ∃ t, planeHigh all s d (G (i + p) (y.floor + 1) (k + q)) t ∧ addFlat all r t n) →
      Node s d (corners G i y.floor k p 0 q) (corners G i y.floor k p 1 q) n := by
    intro p q n ⟨r, h1, t, h2, h3⟩
    have := node_off hs d0 d1 (hG _ _ _) (hG _ _ _) h1 h2 h3
    unfold corners; rw [z]; exact ⟨this.1, this.2.1, this.2.2⟩
  rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl <;> rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl
  · exact key ha
  · exact key hc
  · exact key hb
  · exact key he

/-- how far `splitAt` can be off, for places up to `b` cells -/
def splitOff (f b : Rat) : Rat := 3 * (b * f + 258) * u2

theorem split_off {start f origin x b : Rat} {i : Nat} (hf : 0 ≤ f) (f1 : f ≤ 1) (hi : i < 64) (hs : ab start + 64 ≤ b) (hb : b ≤ 1000000000) (ho : 0 ≤ origin ∧ origin ≤ 256) (h : splitAt all start f origin i x) :
    ab (x - (f * (start + i) + origin)) ≤ splitOff f b := by
  obtain ⟨p, h1, x0, h2, q, h3, h4⟩ := h
  have i0 : (0 : Rat) ≤ i := by exact_mod_cast Nat.zero_le i
  have i1 : (i : Rat) ≤ 63 := by exact_mod_cast (by omega : i ≤ 63)
  have a1 : ab (start * f) ≤ ab start * f := by rw [ab_mul, ab_of_nonneg hf]; exact Rat.le_refl
  have e1 := near2 h1.1 a1
  have a2 : ab (i * f) ≤ 63 * f := by rw [ab_of_nonneg (Rat.mul_nonneg i0 hf)]; exact Rat.mul_le_mul_of_nonneg_right i1 hf
  have e2 := near2 h3.1 a2
  have S := ab_nonneg start
  have bf := Rat.mul_le_mul_of_nonneg_right hs hf
  have sf := Rat.mul_nonneg S hf
  have bf1 : b * f ≤ 1000000000 := by have := mul_le (show 0 ≤ b by grind) (show (0 : Rat) ≤ 1 by decide +kernel) hb f1; grind
  have U := u2_pos
  have t1 : (ab start * f + 1) * u2 ≤ 1 := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (show _ ≤ (2000000000 : Rat) by grind) (Rat.le_of_lt U)) (by decide +kernel)
  have t2 : (63 * f + 1) * u2 ≤ 1 / 10 := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (show _ ≤ (64 : Rat) by grind) (Rat.le_of_lt U)) (by decide +kernel)
  have o1 : ab origin ≤ 256 := by rw [ab_of_nonneg ho.1]; exact ho.2
  have b1 : ab (p + origin) ≤ ab start * f + 257 := by
    have := ab_add (start * f) (p - start * f); rw [show start * f + (p - start * f) = p by grind] at this
    have := ab_add p origin; grind
  have e3 := near2 h2.1 b1
  have t3 : (ab start * f + 257 + 1) * u2 ≤ 1 / 10 := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (show _ ≤ (2000000000 : Rat) by grind) (Rat.le_of_lt U)) (by decide +kernel)
  have b2 : ab (x0 + q) ≤ ab start * f + 63 * f + 258 := by
    have := ab_add (p + origin) (x0 - (p + origin)); rw [show p + origin + (x0 - (p + origin)) = x0 by grind] at this
    have := ab_add (i * f) (q - i * f); rw [show i * f + (q - i * f) = q by grind] at this
    have := ab_add x0 q; grind
  have e4 := near2 h4.1 b2
  have v1 := ab_via x (x0 + q) (f * (start + i) + origin)
  have v2 := ab_add (x0 - (p + origin)) (p - start * f + (q - i * f)); have v3 := ab_add (p - start * f) (q - i * f)
  rw [show x0 - (p + origin) + (p - start * f + (q - i * f)) = x0 + q - (f * (start + i) + origin) by grind] at v2
  have fin : (ab start * f + 1) * u2 + (63 * f + 1) * u2 + (ab start * f + 257 + 1) * u2 + (ab start * f + 63 * f + 258 + 1) * u2 ≤ splitOff f b := by
    unfold splitOff
    rw [← Rat.add_mul, ← Rat.add_mul, ← Rat.add_mul]
    exact Rat.mul_le_mul_of_nonneg_right (by grind) (Rat.le_of_lt U)
  grind

/-- the four products of an octave, `D` is how far the place on the lattice can be off -/
theorem products_near {s y x z X Z D : Rat} (hs : Scale s) {G : Field} (hG : G.Two) (hx : ab (x - X) ≤ D) (hz : ab (z - Z) ≤ D) {r : Rat × Rat × Rat × Rat} (h : products all s y G x z r) :
    ∃ T M E, FourOff s r T M E perlinMax linesMost ∧ ab (T.1 + T.2.1 + T.2.2.1 + T.2.2.2 - G.at X y Z) ≤ 13 / 2 * (D + halfUnit) + 17 / 2 * (2 * u2) := by
  obtain ⟨n, h3, dx, h4, dz, h5, h6⟩ := h
  obtain ⟨d, d0, d1, hd, hn⟩ := nodes_off hs hG h3
  have px := fromCell_off h4; have pz := fromCell_off h5
  obtain ⟨M, E, hme⟩ := lines_off hs d0 d1 (corners_two hG x.floor y.floor z.floor) hn px.1 px.2.1 pz.1 pz.2.1 h6
  refine ⟨_, M, E, hme, ?_⟩
  have e := exact_sum (corners G x.floor y.floor z.floor) d dx dz
  dsimp only at e
  rw [e]
  exact place_off hG px.1 px.2.1 d0 d1 pz.1 pz.2.1 (by have := ab_via (x.floor + dx) x X; grind) (by have := ab_via (z.floor + dz) z Z; grind) hd

theorem products_off {s f y b orun oline run0 line0 : Rat} (hs : Scale s) {G : Field} (hG : G.Two) (hf : 0 ≤ f) (f1 : f ≤ 1) (hb : b ≤ 1000000000) {i j : Nat} (hi : i < 64) (hj : j < 64)
    (hr : ab run0 + 64 ≤ b) (hl : ab line0 + 64 ≤ b) (hor : 0 ≤ orun ∧ orun ≤ 256) (hol : 0 ≤ oline ∧ oline ≤ 256) {r : Rat × Rat × Rat × Rat}
    (h : shiftProducts all s f y G orun oline run0 line0 i j r) :
    ∃ T M E, FourOff s r T M E perlinMax linesMost ∧
      ab (T.1 + T.2.1 + T.2.2.1 + T.2.2.2 - G.at (f * (run0 + i) + orun) y (f * (line0 + j) + oline)) ≤ 13 / 2 * (splitOff f b + halfUnit) + 17 / 2 * (2 * u2) := by
  obtain ⟨x, h1, z, h2, h3⟩ := h
  exact products_near hs hG (split_off hf f1 hi hr hb hor h1) (split_off hf f1 hj hl hb hol h2) h3

/-! ## All octaves -/

/-- the error of a noise with factors, for the frequency `f` -/
def lineOff (f b : Rat) : Rat := linesMost * u + 13 / 2 * (splitOff f b + halfUnit) + 17 / 2 * (2 * u2)
theorem lineOff_pos {f b : Rat} (hf : 0 ≤ f) (hb : 0 ≤ b) : 0 ≤ lineOff f b := by
  have c1 : 0 ≤ splitOff f b := by unfold splitOff; have := Rat.mul_nonneg hb hf; exact Rat.mul_nonneg (by grind) (Rat.le_of_lt u2_pos)
  have c2 : 0 ≤ linesMost * u ∧ 0 ≤ halfUnit ∧ 0 ≤ 17 / 2 * (2 * u2) := by decide +kernel
  unfold lineOff
  exact Rat.add_nonneg (Rat.add_nonneg c2.1 (Rat.mul_nonneg (by decide +kernel) (Rat.add_nonneg c1 c2.2.1))) c2.2.2

/-- what two sums at once change, when their results together are at most `T` -/
def roundOff (T : Rat) : Rat := u * T + 2 * speck
theorem roundOff_pos {T : Rat} (h : 0 ≤ T) : 0 ≤ roundOff T :=
  Rat.add_nonneg (Rat.mul_nonneg (Rat.le_of_lt u_pos) h) (by decide +kernel)

/-- what the errors of the first `n` octaves add up to, for amplitudes with the sum `T` -/
def linesOff (T b : Rat) (o : Nat → Pitch) : Nat → Rat
  | 0 => 0
  | n + 1 => linesOff T b o n + amp o n * lineOff (freq o n) b + 2 * roundOff T

/-- the sum of the amplitudes, times `PERLIN_MAX` -/
def amps (o : Nat → Pitch) (n : Nat) : Rat := sum n fun i => amp o i * perlinMax

theorem regroup (R Q S a x y z w g : Rat) : R + a * x + a * z + (Q + a * y + a * w) - (S + a * g) = R + Q - S + a * (x + y + z + w - g) := by grind

/-- two sums at once: what they add to the errors together -/
theorem two_sums {r t p q r' t' R Q P S mr mt mp mq er et ep eq T : Rat} (h1 : Rounds (r + p) r') (h2 : Rounds (t + q) t') (hr : ab R ≤ mr ∧ ab (r - R) ≤ er)
    (ht : ab Q ≤ mt ∧ ab (t - Q) ≤ et) (hp : ab P ≤ mp ∧ ab (p - P) ≤ ep) (hq : ab S ≤ mq ∧ ab (q - S) ≤ eq) (hT : mr + mp + (mt + mq) + (er + ep + (et + eq)) ≤ T) (T1 : T ≤ 1048576) :
    ∃ er' et', (ab (R + P) ≤ mr + mp ∧ ab (r' - (R + P)) ≤ er') ∧ (ab (Q + S) ≤ mt + mq ∧ ab (t' - (Q + S)) ≤ et') ∧ er' + et' ≤ er + ep + (et + eq) + roundOff T := by
  have pos := ab_nonneg
  have r0 := pos R; have r1 := pos (r - R); have r2 := pos Q; have r3 := pos (t - Q); have r4 := pos P; have r5 := pos (p - P); have r6 := pos S; have r7 := pos (q - S)
  have a := ab_add R P; have b := ab_add Q S
  have c := ab_add (r - R) (p - P); rw [show r - R + (p - P) = r + p - (R + P) by grind] at c
  have d := ab_add (t - Q) (q - S); rw [show t - Q + (q - S) = t + q - (Q + S) by grind] at d
  have e := ab_add (R + P) (r + p - (R + P)); rw [show R + P + (r + p - (R + P)) = r + p by grind] at e
  have f := ab_add (Q + S) (t + q - (Q + S)); rw [show Q + S + (t + q - (Q + S)) = t + q by grind] at f
  have g := h1.part (by grind); have h := h2.part (by grind)
  have i := ab_via r' (r + p) (R + P); have j := ab_via t' (t + q) (Q + S)
  have k := Rat.mul_le_mul_of_nonneg_left (show ab (r + p) + ab (t + q) ≤ T by grind) (Rat.le_of_lt u_pos)
  exact ⟨er + ep + (u * ab (r + p) + speck), et + eq + (u * ab (t + q) + speck), ⟨by grind, by grind⟩, ⟨by grind, by grind⟩, by unfold roundOff; grind⟩

theorem linesOff_mono {T b : Rat} {o : Nat → Pitch} (hT : 0 ≤ T) (hb : 0 ≤ b) (n : Nat) (ho : ∀ i < n, 0 ≤ amp o i ∧ 0 ≤ freq o i) : 0 ≤ linesOff T b o n ∧ 0 ≤ amps o n ∧
    ∀ j ≤ n, linesOff T b o j ≤ linesOff T b o n ∧ amps o j ≤ amps o n := by
  induction n with
  | zero => exact ⟨Rat.le_refl, Rat.le_refl, fun j hj => by rw [show j = 0 by omega]; exact ⟨Rat.le_refl, Rat.le_refl⟩⟩
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih fun i hi => ho i (by omega)
    obtain ⟨a0, f0⟩ := ho n (by omega)
    have g1 : linesOff T b o n ≤ linesOff T b o n + amp o n * lineOff (freq o n) b + 2 * roundOff T := by
      have := Rat.mul_nonneg a0 (lineOff_pos f0 hb); have := roundOff_pos hT; grind
    have g2 : amps o n ≤ amps o n + amp o n * perlinMax := by
      have := Rat.mul_nonneg a0 (show 0 ≤ perlinMax by decide +kernel); grind
    change linesOff T b o n ≤ linesOff T b o (n + 1) at g1; change amps o n ≤ amps o (n + 1) at g2
    refine ⟨Rat.le_trans h1 g1, Rat.le_trans h2 g2, fun j hj => ?_⟩
    rcases (by omega : j ≤ n ∨ j = n + 1) with h | h
    · have := h3 j h; exact ⟨Rat.le_trans this.1 g1, Rat.le_trans this.2 g2⟩
    · rw [h]; exact ⟨Rat.le_refl, Rat.le_refl⟩

/-- what is checked about the shift noise in tile.c. `T` is the most that any sum can be -/
structure LinesFit (o : Nat → Pitch) (n : Nat) (T b : Rat) : Prop where
  scale : ∀ i < 2 * n, Scale (amp o i)
  freq : ∀ i < 2 * n, 0 ≤ freq o i ∧ freq o i ≤ 1
  most : amps o (2 * n) + linesOff T b o (2 * n) ≤ T
  small : T ≤ 1048576
  pos : 0 ≤ T

/-- **The shift noise in tile.c**: it is `linesOff` away from the exact one at most, and what the last sum adds to that -/
theorem addShift_off {o : Nat → Pitch} {n : Nat} {T b run0 line0 v : Rat} {y orun oline : Nat → Rat} {G : Nat → Field} (hf : LinesFit o n T b) (hG : ∀ i, (G i).Two)
    (hb : b ≤ 1000000000) {i j : Nat} (hi : i < 64) (hj : j < 64) (hr : ab run0 + 64 ≤ b) (hl : ab line0 + 64 ≤ b) (hor : ∀ k, 0 ≤ orun k ∧ orun k ≤ 256) (hol : ∀ k, 0 ≤ oline k ∧ oline k ≤ 256)
    (h : addShift all o n y orun oline G run0 line0 i j v) :
    let X := sum (2 * n) fun k => amp o k * (G k).at (freq o k * (run0 + i) + orun k) (y k) (freq o k * (line0 + j) + oline k)
    ab (v - X) ≤ linesOff T b o (2 * n) + roundOff T := by
  intro X
  obtain ⟨⟨r, t⟩, h1, h2⟩ := h
  have b0 : 0 ≤ b := by have := ab_nonneg run0; grind
  have pos : ∀ k < 2 * n, 0 ≤ amp o k ∧ 0 ≤ freq o k := fun k hk => ⟨Rat.le_of_lt (hf.scale k hk).pos, (hf.freq k hk).1⟩
  have T0 := hf.pos
  obtain ⟨m0, m1, mono⟩ := linesOff_mono (T := T) (b := b) T0 b0 (2 * n) pos
  let V := fun k => amp o k * (G k).at (freq o k * (run0 + i) + orun k) (y k) (freq o k * (line0 + j) + oline k)
  have inv := loop_spec (P := fun k (s : Rat × Rat) => ∃ R Q mr mt er et, (ab R ≤ mr ∧ ab (s.1 - R) ≤ er) ∧ (ab Q ≤ mt ∧ ab (s.2 - Q) ≤ et) ∧ mr + mt ≤ amps o k ∧
      er + et + ab (R + Q - sum k V) ≤ linesOff T b o k)
    (by
      have z : ab (0 - 0) ≤ 0 := by decide +kernel
      have z' : ab 0 ≤ 0 := by decide +kernel
      exact ⟨0, 0, 0, 0, 0, 0, ⟨z', z⟩, ⟨z', z⟩, by show (0 : Rat) + 0 ≤ 0; decide +kernel, by show 0 + 0 + ab (0 + 0 - 0) ≤ 0; decide +kernel⟩)
    (fun k hk s r hs hr' => by
      obtain ⟨R, Q, mr, mt, er, et, a1, a2, a3, a4⟩ := hs
      obtain ⟨p, b1, r1, b2, t1, b3, r2, b4, t2, b5, rfl⟩ := hr'
      have S := hf.scale k hk
      obtain ⟨E1, M, E, c1, c2⟩ := products_off S (hG k) (hf.freq k hk).1 (hf.freq k hk).2 hb hi hj hr hl (hor k) (hol k) b1
      have s0 := Rat.le_of_lt S.pos
      have un : ∀ {p T m e : Rat}, Off (p / amp o k) T m e → ab (amp o k * T) ≤ amp o k * m ∧ ab (p - amp o k * T) ≤ amp o k * (e * u) := by
        intro p T m e h
        have e1 : amp o k * (p / amp o k) = p := by rw [Rat.mul_comm]; exact Rat.div_mul_cancel (by have := S.pos; grind)
        have h1 := Rat.mul_le_mul_of_nonneg_left h.most s0; have h2 := Rat.mul_le_mul_of_nonneg_left h.off s0
        rw [← ab_mul_nonneg s0] at h1 h2
        exact ⟨h1, by rw [show p - amp o k * T = amp o k * (p / amp o k - T) by grind]; exact h2⟩
      have o0 := un c1.o0; have o1 := un c1.o1; have o2 := un c1.o2; have o3 := un c1.o3
      have mm := Rat.mul_le_mul_of_nonneg_left c1.most s0
      have ee := Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_right c1.off (Rat.le_of_lt u_pos)) s0
      have dd := Rat.mul_le_mul_of_nonneg_left c2 s0
      rw [← ab_mul_nonneg s0] at dd
      have nx := mono (k + 1) (by omega)
      have lk : linesOff T b o (k + 1) = linesOff T b o k + amp o k * lineOff (freq o k) b + 2 * roundOff T := rfl
      have lo : lineOff (freq o k) b = linesMost * u + (13 / 2 * (splitOff (freq o k) b + halfUnit) + 17 / 2 * (2 * u2)) := by unfold lineOff; grind
      have ak : amps o (k + 1) = amps o k + amp o k * perlinMax := rfl
      have sk : sum (k + 1) V = sum k V + amp o k * (G k).at (freq o k * (run0 + i) + orun k) (y k) (freq o k * (line0 + j) + oline k) := rfl
      have most := hf.most
      generalize (G k).at (freq o k * (run0 + i) + orun k) (y k) (freq o k * (line0 + j) + oline k) = g at dd sk
      generalize 13 / 2 * (splitOff (freq o k) b + halfUnit) + 17 / 2 * (2 * u2) = D0 at dd lo
      generalize linesMost * u = D1 at ee lo
      rw [lo, Rat.mul_add] at lk
      generalize perlinMax = pm at mm ak
      have mm : amp o k * M.1 + amp o k * M.2.1 + (amp o k * M.2.2.1 + amp o k * M.2.2.2) ≤ amp o k * pm := by grind
      have ee : amp o k * (E.1 * u) + amp o k * (E.2.1 * u) + (amp o k * (E.2.2.1 * u) + amp o k * (E.2.2.2 * u)) ≤ amp o k * D1 := by grind
      have x0 := ab_nonneg (R + Q - sum k V); have x1 := Rat.le_trans (ab_nonneg _) dd
      have tp := roundOff_pos T0
      have y0 := Rat.le_trans (ab_nonneg _) o2.1; have y1 := Rat.le_trans (ab_nonneg _) o2.2; have y2 := Rat.le_trans (ab_nonneg _) o3.1; have y3 := Rat.le_trans (ab_nonneg _) o3.2
      have full : amps o k + amp o k * pm + (linesOff T b o k + (amp o k * D1 + amp o k * D0) + 2 * roundOff T) ≤ T := by rw [← ak, ← lk]; grind
      clear nx
      have c := two_sums (T := T) b2.near b3.near a1 a2 o0 o1 (by grind) hf.small
      obtain ⟨er', et', d1, d2, d3⟩ := c
      obtain ⟨er2, et2, e1, e2, e3⟩ := two_sums (T := T) b4.near b5.near d1 d2 o2 o3 (by grind) hf.small
      refine ⟨_, _, _, _, er2, et2, e1, e2, by rw [ak]; grind, ?_⟩
      have f1 := ab_add (R + Q - sum k V) (amp o k * (E1.1 + E1.2.1 + E1.2.2.1 + E1.2.2.2 - g))
      have f2 : R + amp o k * E1.1 + amp o k * E1.2.2.1 + (Q + amp o k * E1.2.1 + amp o k * E1.2.2.2) - sum (k + 1) V = R + Q - sum k V +
        amp o k * (E1.1 + E1.2.1 + E1.2.2.1 + E1.2.2.2 - g) := by rw [sk]; exact regroup ..
      rw [f2, lk]; grind)
    h1
  obtain ⟨R, Q, mr, mt, er, et, a1, a2, a3, a4⟩ := inv
  dsimp only at a1 a2
  have most := hf.most
  have k1 := ab_nonneg (R + Q - sum (2 * n) V)
  have c := h2.near.part (by
    have := ab_add R (r - R); rw [show R + (r - R) = r by grind] at this; have := ab_add Q (t - Q); rw [show Q + (t - Q) = t by grind] at this
    have := ab_add r t; have := hf.small; grind)
  have d : ab (r + t) ≤ T := by
    have := ab_add R (r - R); rw [show R + (r - R) = r by grind] at this; have := ab_add Q (t - Q); rw [show Q + (t - Q) = t by grind] at this
    have := ab_add r t; grind
  have e := Rat.mul_le_mul_of_nonneg_left d (Rat.le_of_lt u_pos)
  have f := ab_via v (r + t) (sum (2 * n) V)
  have g := ab_add (r - R + (t - Q)) (R + Q - sum (2 * n) V); have h := ab_add (r - R) (t - Q)
  rw [show r - R + (t - Q) + (R + Q - sum (2 * n) V) = r + t - sum (2 * n) V by grind] at g
  have sp : 0 ≤ speck := by decide +kernel
  show ab (v - sum (2 * n) V) ≤ _
  unfold roundOff; grind

/-! ## In a tile -/

/-- the first cell of tile `t` -/
def tile0 (t : Int) : Rat := 64 * t

/-- `s->su` and `s->sv` for cell `i j` of a tile: how far it is shifted, in cells -/
def World.suBy (w : World) {m : Type → Type} [Monad m] (A : Arith m) (tx tz : Int) (i j : Nat) : m Rat :=
  addShift A w.k.shift w.k.ns (fun k => (w.shift k).b) (fun k => (w.shift k).c) (fun k => (w.shift k).a) (fun k => (w.shift k).field.kji) (tile0 tz) (tile0 tx) j i
def World.svBy (w : World) {m : Type → Type} [Monad m] (A : Arith m) (tx tz : Int) (i j : Nat) : m Rat :=
  addShift A w.k.shift w.k.ns (fun k => (w.shift k).c) (fun k => (w.shift k).b) (fun k => (w.shift k).a) (fun k => (w.shift k).field.jki) (tile0 tx) (tile0 tz) i j
abbrev World.su (w : World) (tx tz : Int) (i j : Nat) : Can Rat := w.suBy all tx tz i j
abbrev World.sv (w : World) (tx tz : Int) (i j : Nat) : Can Rat := w.svBy all tx tz i j

/-- no sum in it is over this -/
def shiftMost : Rat := 10

/-- what the shift is, and where that puts a cell in its block, in units of 4 cells -/
def oursShift (k : Consts) : Est := ⟨amps k.shift (2 * k.ns), linesOff shiftMost reach k.shift (2 * k.ns) + roundOff shiftMost⟩
def blockEst (k : Consts) : Est := ((Est.round ⟨7 / 8, 0⟩).plus ((oursShift k).times (1 / 4)).round).round

/-- a tile that is near enough to the middle of the world -/
def Close (t : Int) : Prop := ab (tile0 t) + 64 ≤ reach

theorem Close.cell {t : Int} (h : Close t) {i : Nat} (hi : i < 64) : ab ((64 * t + i : Int) : Rat) ≤ reach := by
  have i0 : (0 : Rat) ≤ i := by exact_mod_cast Nat.zero_le i
  have i1 : (i : Rat) ≤ 63 := by exact_mod_cast (by omega : i ≤ 63)
  unfold Close tile0 at h
  have := ab_add (64 * t) i; rw [ab_of_nonneg i0] at this; push_cast; grind

theorem shift_ours {w : World} (hw : w.Ok) (hf : LinesFit w.k.shift w.k.ns shiftMost reach) {tx tz : Int} (hx : Close tx) (hz : Close tz) {i j : Nat} (hi : i < 64) (hj : j < 64) :
    (∀ {s}, w.su tx tz i j s → (oursShift w.k).Of s (w.shiftX (64 * tx + i : Int) (64 * tz + j : Int))) ∧
    (∀ {s}, w.sv tx tz i j s → (oursShift w.k).Of s (w.shiftZ (64 * tx + i : Int) (64 * tz + j : Int))) := by
  have rb : reach ≤ 1000000000 := by decide +kernel
  have most : ∀ (V : Nat → Rat), (∀ k, ab (V k) ≤ perlinMax) → ab (sum (2 * w.k.ns) fun k => amp w.k.shift k * V k) ≤ amps w.k.shift (2 * w.k.ns) := by
    intro V hV
    refine Rat.le_trans (ab_sum _ _) (sum_le fun k hk => ?_)
    have := Rat.le_of_lt (hf.scale k hk).pos
    rw [ab_mul_nonneg this]; exact Rat.mul_le_mul_of_nonneg_left (hV k) this
  constructor
  · intro s h
    have a := addShift_off hf (fun k => (w.shift k).field_two.kji) rb hj hi hz hx (fun k => (hw.shift k).c) (fun k => (hw.shift k).a) h
    refine ⟨most _ fun k => field_le (w.shift k).field_two _ _ _, ?_⟩
    dsimp only at a
    simp only [at_kji] at a
    unfold World.shiftX Perlin.exact tile0 at *
    push_cast; exact a
  · intro s h
    have a := addShift_off hf (fun k => (w.shift k).field_two.jki) rb hi hj hx hz (fun k => (hw.shift k).b) (fun k => (hw.shift k).a) h
    refine ⟨most _ fun k => field_le (w.shift k).field_two.jki _ _ _, ?_⟩
    dsimp only at a
    unfold World.shiftZ Perlin.exactZ tile0 at *
    push_cast; exact a

theorem inBlock_off {k : Consts} {i : Nat} (hi : i < 8) {s S t : Rat} (hs : (oursShift k).Of s S) (hk : (blockEst k).m + (blockEst k).e ≤ 1048576) (h : inBlock all i s t) :
    (blockEst k).Of t ((i - 7 / 2 + S) / 4) := by
  obtain ⟨a, h1, b, h2, h3⟩ := h
  have i0 : (0 : Rat) ≤ i := by exact_mod_cast Nat.zero_le i
  have i1 : (i : Rat) ≤ 7 := by exact_mod_cast (by omega : i ≤ 7)
  have c : Est.Of ⟨7 / 8, 0⟩ (((i : Rat) - 7 / 2) * (1 / 4)) (((i : Rat) - 7 / 2) * (1 / 4)) :=
    ⟨by rw [ab_le]; constructor <;> grind, by rw [show ∀ x : Rat, x - x = 0 from fun x => by grind, ab_zero]; exact Rat.le_refl⟩
  have c' := c.round h1 (by decide +kernel)
  have d := hs.times (1 / 4)
  have h2 : b = 1 / 4 * s ∨ Rounds (1 / 4 * s) b := by rw [Rat.mul_comm (1 / 4) s]; exact h2
  have pos : ∀ {s : Est} {x X : Rat}, s.Of x X → s.m + s.e ≤ s.round.m + s.round.e := fun h => Est.round_ge h.m0 h.e0
  have low : ((oursShift k).times (1 / 4)).m + ((oursShift k).times (1 / 4)).e ≤ 1048576 ∧ ((Est.round ⟨7 / 8, 0⟩).plus ((oursShift k).times (1 / 4)).round).m +
      ((Est.round ⟨7 / 8, 0⟩).plus ((oursShift k).times (1 / 4)).round).e ≤ 1048576 := by
    have p0 := pos d
    have q0 := c'.m0; have q1 := c'.e0
    have r0 : 0 ≤ ((oursShift k).times (1 / 4)).round.m := d.m0
    have r1 : 0 ≤ ((oursShift k).times (1 / 4)).round.e := by
      have := Rat.mul_nonneg (Rat.le_of_lt u_pos) (Rat.add_nonneg d.m0 d.e0); have : 0 ≤ speck := by decide +kernel
      have := d.e0; unfold Est.round; dsimp only; grind
    have p1 := Est.round_ge (s := (Est.round ⟨7 / 8, 0⟩).plus ((oursShift k).times (1 / 4)).round) (Rat.add_nonneg q0 r0) (Rat.add_nonneg q1 r1)
    have : (blockEst k).m + (blockEst k).e = ((Est.round ⟨7 / 8, 0⟩).plus ((oursShift k).times (1 / 4)).round).round.m + ((Est.round ⟨7 / 8, 0⟩).plus ((oursShift k).times (1 / 4)).round).round.e := rfl
    have e1 : ((Est.round ⟨7 / 8, 0⟩).plus ((oursShift k).times (1 / 4)).round).m = (Est.round ⟨7 / 8, 0⟩).m + ((oursShift k).times (1 / 4)).round.m := rfl
    have e2 : ((Est.round ⟨7 / 8, 0⟩).plus ((oursShift k).times (1 / 4)).round).e = (Est.round ⟨7 / 8, 0⟩).e + ((oursShift k).times (1 / 4)).round.e := rfl
    constructor <;> grind
  have d' := d.round h2 low.1
  have r := c'.add d' h3.near low.2
  rw [show ((i : Rat) - 7 / 2 + S) / 4 = ((i : Rat) - 7 / 2) * (1 / 4) + 1 / 4 * S by grind]; exact r

end MeasureProof
