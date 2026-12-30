import MeasureProof.Sums
import MeasureProof.Tables

/-! # A world, and its climate without rounding

`placeX` and `placeZ` are where the shift moves a cell to and `exact` a climate value there, all without any rounding. `game_value` says how far cubiomes can
be from that. tile.c is compared with the same numbers. -/

namespace MeasureProof

/-- the numbers in fast.c that are the same for all seeds. There are two of these, for normal worlds and for large biomes -/
structure Consts where
  /-- the octaves of the shift noise and of the climate values, and how many there are -/
  shift : Nat → Pitch
  ns : Nat
  oct : Nat → Nat → Pitch
  n : Nat → Nat
  /-- `near`, `rest`, and `h`, `coarse`, `end`, `slack` of `fit[0]` -/
  near : Nat → Rat
  rest : Nat → Nat → Rat
  h : Nat → Nat
  coarse : Nat → Nat
  «end» : Nat → Nat
  slack0 : Nat → Rat
  slack1 : Nat → Rat

/-- `n / 2^k` -/
def fraction (x : Nat × Nat) : Rat := (x.1 : Rat) / (2 ^ x.2 : Nat)

/-- the numbers from Tables.lean, for normal worlds (0) and large biomes (1) -/
def consts (lb : Nat) : Consts :=
  let t := fun a => (Tables.worlds.getD lb []).getD a ([], (0, 0), (0, 0, 0), ((0, 0), (0, 0)), [])
  let o := fun a j => let r := (t a).1.getD j []; Pitch.mk (fraction (r.getD 0 (0, 0))) (fraction (r.getD 1 (0, 0))) (fraction (r.getD 2 (0, 0))) (fraction (r.getD 3 (0, 0))) (fraction (r.getD 4 (0, 0)))
  { shift := o 5, ns := (t 5).1.length, oct := o, n := fun a => (t a).1.length, near := fun a => fraction (t a).2.1, rest := fun a i => fraction ((t a).2.2.2.2.getD i (0, 0))
    h := fun a => (t a).2.2.1.1, coarse := fun a => (t a).2.2.1.2.1, «end» := fun a => (t a).2.2.1.2.2, slack0 := fun a => fraction (t a).2.2.2.1.1, slack1 := fun a => fraction (t a).2.2.2.1.2 }

/-- and the noises that `setBiomeSeed` makes from the seed. Number `i` is octave `i / 2` of the first or the second half -/
structure World where
  k : Consts
  shift : Nat → Perlin
  oct : Nat → Nat → Perlin

structure World.Ok (w : World) : Prop where
  shift : ∀ i, (w.shift i).Ok
  oct : ∀ a i, (w.oct a i).Ok

/-- the amplitude of octave `i` -/
def amp (o : Nat → Pitch) (i : Nat) : Rat := (o (i / 2)).amp

/-- a noise on the plane that the climate is on -/
def Perlin.exact (p : Perlin) (f X Z : Rat) : Rat := p.field.at (f * X + p.a) p.b (f * Z + p.c)
/-- and on the one of the shift in z, that is at 0 in the third direction -/
def Perlin.exactZ (p : Perlin) (f X Z : Rat) : Rat := p.field.jki.at (f * X + p.b) p.c (f * Z + p.a)

/-- how far a place is shifted, in cells -/
def World.shiftX (w : World) (X Z : Rat) : Rat := sum (2 * w.k.ns) fun i => amp w.k.shift i * (w.shift i).exact (freq w.k.shift i) X Z
def World.shiftZ (w : World) (X Z : Rat) : Rat := sum (2 * w.k.ns) fun i => amp w.k.shift i * (w.shift i).exactZ (freq w.k.shift i) X Z

/-- where cell `x z` is after that -/
def World.placeX (w : World) (x z : Int) : Rat := x + w.shiftX x z
def World.placeZ (w : World) (x z : Int) : Rat := z + w.shiftZ x z

/-- climate value `a`, times 10000 -/
def World.exact (w : World) (a : Nat) (X Z : Rat) : Rat := sum (2 * w.k.n a) fun i => amp (w.k.oct a) i * (w.oct a i).exact (freq (w.k.oct a) i) X Z

/-! ## cubiomes -/

/-- the octaves of both halves in cubiomes' order -/
def pairs (o : Nat → Pitch) (p : Nat → Perlin) : Nat → Pair2 := fun j => ⟨(o j).lac, (o j).ampf, p (2 * j), p (2 * j + 1)⟩

/-- `px` and `pz` for a cell, and the climate values. Times 10000 they are what is rounded towards 0 -/
def World.gamePlace (w : World) (x z : Int) : Can (Rat × Rat) := MeasureProof.gamePlace all (pairs w.k.shift w.shift) w.k.ns x z
def World.gameFloat (w : World) (a : Nat) (p : Rat × Rat) : Can Rat := MeasureProof.gameFloat all (pairs (w.k.oct a) (w.oct a)) (w.k.n a) p

/-- how far out a cell can be: 2^24 cells are 67 million blocks, more than twice as far as the world border -/
def reach : Rat := 16777216

/-- the shift in cubiomes, and the place -/
def shiftEst (k : Consts) : Est := ((estSum (gameTerm 4 reach 0 k.shift) (2 * k.ns)).times 4).round
def placeEst (k : Consts) : Rat := (shiftEst k).e + (reach + 21) * u2
/-- a climate value, and the same times 10000 -/
def floatEst (k : Consts) (a : Nat) : Est := estSum (gameTerm 10000 (reach + 20) (placeEst k) (k.oct a)) (2 * k.n a)
def gameEst (k : Consts) (a : Nat) : Est := ((floatEst k a).times 10000).round

/-- what is checked about the numbers, for cubiomes -/
structure Consts.Game (k : Consts) : Prop where
  shift : ∀ j < k.ns, (k.shift j).Ok (reach + 20)
  oct : ∀ a < 5, ∀ j < k.n a, (k.oct a j).Ok (reach + 20)
  shiftFine : Fine (gameTerm 4 reach 0 k.shift) (2 * k.ns)
  octFine : ∀ a < 5, Fine (gameTerm 10000 (reach + 20) (placeEst k) (k.oct a)) (2 * k.n a)
  small : (shiftEst k).m + (shiftEst k).e ≤ 12
  value : ∀ a < 5, (gameEst k a).m + (gameEst k a).e ≤ 1000000

theorem pick_noise (p : Nat → Perlin) (i : Nat) : (if i % 2 = 0 then p (2 * (i / 2)) else p (2 * (i / 2) + 1)) = p i := by
  split <;> congr 1 <;> omega

theorem sum_scale {n : Nat} {c : Rat} (hc : 0 < c) (o : Nat → Pitch) (V : Nat → Rat) : c * (sum n fun i => (o (i / 2)).amp / c * V i) = sum n fun i => amp o i * V i := by
  rw [← sum_mul]
  refine sum_congr fun i _ => ?_
  have : c * ((o (i / 2)).amp / c) = (o (i / 2)).amp := by rw [Rat.mul_comm]; exact Rat.div_mul_cancel (by grind)
  rw [← Rat.mul_assoc, this]; rfl

theorem Pitch.Ok.less {p : Pitch} {b c : Rat} (h : p.Ok b) (hc : c ≤ b) : p.Ok c := by
  refine { h with small := ?_ }
  have := h.small; have h0 := h.f0; have h1 := h.f1
  have := Rat.mul_le_mul_of_nonneg_right hc (show 0 ≤ p.f0 + 1 / 1000000 by grind); have := Rat.mul_le_mul_of_nonneg_right hc (show 0 ≤ p.f1 + 1 / 1000000 by grind)
  constructor <;> grind

/-- the exact value of the sum is not over what `Est` has, whatever the calculation gives -/
theorem Est.scaled {t : Est} {c x X r : Rat} (h : t.Of x X) (hr : r = x * c ∨ Rounds (x * c) r) (hs : (t.times c).round.m + (t.times c).round.e ≤ 1000000) :
    (t.times c).round.Of r (c * X) := by
  have a := h.times c
  refine a.round (by rw [Rat.mul_comm] at hr; exact hr) ?_
  have := Est.round_ge a.m0 a.e0; grind

theorem game_place {w : World} (hw : w.Ok) (hk : w.k.Game) {x z : Int} (hx : ab x ≤ reach) (hz : ab z ≤ reach) {p : Rat × Rat} (h : w.gamePlace x z p) :
    (ab (p.1 - w.placeX x z) ≤ placeEst w.k ∧ ab p.1 ≤ reach + 20) ∧ (ab (p.2 - w.placeZ x z) ≤ placeEst w.k ∧ ab p.2 ≤ reach + 20) := by
  obtain ⟨sx, h1, tx, h2, px, h3, sz, h4, tz, h5, pz, h6, rfl⟩ := h
  have r0 : 0 ≤ reach := by decide +kernel
  have same : ∀ y : Rat, ab (y - y) ≤ 0 := fun y => by rw [show y - y = 0 by grind, ab_zero]; exact Rat.le_refl
  have hs := fun j hj => (hk.shift j hj).less (c := reach) (by decide +kernel)
  have hq : ∀ j < w.k.ns, (pairs w.k.shift w.shift j).f = (w.k.shift j).lac ∧ (pairs w.k.shift w.shift j).amp = (w.k.shift j).ampf ∧ (pairs w.k.shift w.shift j).p.Ok ∧
      (pairs w.k.shift w.shift j).q.Ok := fun j _ => ⟨rfl, rfl, hw.shift _, hw.shift _⟩
  have X := double_off (b := reach) (e := 0) (c := 4) (by decide +kernel) hs hq (fun p f => p.exact f x z) (fun p hp f g d f0 hg hb x' y' z' v h1 h2 h3 h4 => by
    have a := scale_off hx (same x) hg f0 h1.1; have c := scale_off hz (same z) hg f0 h3.1
    have t : (reach * (f + d) + 1) * u2 ≤ 1 := by
      exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (show _ ≤ (16777216 : Rat) by grind) (Rat.le_of_lt u2_pos)) (by decide +kernel)
    exact perlin_game hp h4 (by grind) (by grind) hb (h2.2 rfl) a.1 c.1) (fun p f => field_le p.field_two _ _ _) r0 hk.shiftFine h1
  have Z := double_off (b := reach) (e := 0) (c := 4) (by decide +kernel) hs hq (fun p f => p.exactZ f x z) (fun p hp f g d f0 hg hb x' y' z' v h1 h2 h3 h4 => by
    have a := scale_off hz (same z) hg f0 h1.1; have c := scale_off hx (same x) hg f0 h2.1
    have t : (reach * (f + d) + 1) * u2 ≤ 1 := by
      exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (show _ ≤ (16777216 : Rat) by grind) (Rat.le_of_lt u2_pos)) (by decide +kernel)
    exact perlin_side hp h4 (by grind) (by grind) hb (h3.2 rfl) a.1 c.1) (fun p f => field_le p.field_two.jki _ _ _) r0 hk.shiftFine h4
  have hsm := hk.small
  have X' := Est.scaled X h2 (by show (shiftEst w.k).m + (shiftEst w.k).e ≤ _; grind)
  have Z' := Est.scaled Z h5 (by show (shiftEst w.k).m + (shiftEst w.k).e ≤ _; grind)
  rw [sum_scale (by decide +kernel)] at X' Z'
  simp only [pairs, pick_noise] at X' Z'
  have fin : ∀ {y s S r : Rat}, ab y ≤ reach → (shiftEst w.k).Of s S → Rounds2 (y + s) r → ab (r - (y + S)) ≤ placeEst w.k ∧ ab r ≤ reach + 20 := by
    intro y s S r hy hs hr
    have a := hs.abs; have b := ab_add y s
    have c := near2 hr (b := reach + 20) (by grind)
    have d := ab_via r (y + s) (y + S); rw [show y + s - (y + S) = s - S by grind] at d
    have := hs.off
    have e := ab_add (y + s) (r - (y + s)); rw [show y + s + (r - (y + s)) = r by grind] at e
    have f : (reach + 20 + 1) * u2 ≤ 1 := by decide +kernel
    refine ⟨by unfold placeEst; grind, by grind⟩
  exact ⟨fin hx X' h3.1, fin hz Z' h6.1⟩

/-- **How far a climate value in cubiomes can be from the exact one** -/
theorem game_value {w : World} (hw : w.Ok) (hk : w.k.Game) {x z : Int} (hx : ab x ≤ reach) (hz : ab z ≤ reach) {p : Rat × Rat} (hp : w.gamePlace x z p) {a : Nat} (ha : a < 5)
    {s v : Rat} (h1 : w.gameFloat a p s) (h2 : all.mul s 10000 v) : (gameEst w.k a).Of v (w.exact a (w.placeX x z) (w.placeZ x z)) ∧ ab s ≤ (floatEst w.k a).m + (floatEst w.k a).e := by
  obtain ⟨⟨x1, x2⟩, z1, z2⟩ := game_place hw hk hx hz hp
  have hq : ∀ j < w.k.n a, (pairs (w.k.oct a) (w.oct a) j).f = (w.k.oct a j).lac ∧ (pairs (w.k.oct a) (w.oct a) j).amp = (w.k.oct a j).ampf ∧ (pairs (w.k.oct a) (w.oct a) j).p.Ok ∧
      (pairs (w.k.oct a) (w.oct a) j).q.Ok := fun j _ => ⟨rfl, rfl, hw.oct _ _, hw.oct _ _⟩
  have V := double_off (b := reach + 20) (e := placeEst w.k) (c := 10000) (by decide +kernel) (hk.oct a ha) hq (fun p f => p.exact f (w.placeX x z) (w.placeZ x z))
    (fun p hp f g d f0 hg hb x' y' z' v h1 h2 h3 h4 => by
      have a := scale_off x2 x1 hg f0 h1.1; have c := scale_off z2 z1 hg f0 h3.1
      have t : ((reach + 20) * (f + d) + 1) * u2 ≤ 1 := by
        exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (show _ ≤ (16777216 : Rat) by grind) (Rat.le_of_lt u2_pos)) (by decide +kernel)
      exact perlin_game hp h4 (by grind) (by grind) hb (h2.2 rfl) a.1 c.1) (fun p f => field_le p.field_two _ _ _) (by decide +kernel) (hk.octFine a ha) h1
  have V' := Est.scaled V h2 (hk.value a ha)
  rw [sum_scale (by decide +kernel)] at V'
  simp only [pairs, pick_noise] at V'
  exact ⟨V', V.abs⟩

/-! ## The numbers from the C code -/

def Pitch.okB (p : Pitch) (b : Rat) : Bool := decide (p.lac = p.f0) && decide (0 ≤ p.f0) && decide (0 ≤ p.f1) &&
  (decide (b * (p.f0 + 1 / 1000000) + 2 ≤ 16777215) && decide (b * (p.f1 + 1 / 1000000) + 2 ≤ 16777215)) && (decide (0 ≤ p.amp) && decide (p.amp ≤ 10000)) &&
  (decide (0 ≤ p.ampf) && decide (p.ampf ≤ 10000)) && decide (ab (p.lac * ratio - p.f1) + (p.lac * ratio + 1) * u2 ≤ 1 / 1000000)
theorem Pitch.ok_of {p : Pitch} {b : Rat} (h : p.okB b = true) : p.Ok b := by
  unfold Pitch.okB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

def Consts.gameB (k : Consts) : Bool := (List.range k.ns).all (fun j => (k.shift j).okB (reach + 20)) &&
  (List.range 5).all (fun a => (List.range (k.n a)).all fun j => (k.oct a j).okB (reach + 20)) && fineB (gameTerm 4 reach 0 k.shift) (2 * k.ns) &&
  (List.range 5).all (fun a => fineB (gameTerm 10000 (reach + 20) (placeEst k) (k.oct a)) (2 * k.n a)) && decide ((shiftEst k).m + (shiftEst k).e ≤ 12) &&
  (List.range 5).all fun a => decide ((gameEst k a).m + (gameEst k a).e ≤ 1000000)
theorem Consts.game_of {k : Consts} (h : k.gameB = true) : k.Game := by
  unfold Consts.gameB at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact ⟨fun j hj => Pitch.ok_of (h.1.1.1.1.1 j hj), fun a ha j hj => Pitch.ok_of (h.1.1.1.1.2 a ha j hj), fine_of h.1.1.1.2, fun a ha => fine_of (h.1.1.2 a ha), h.1.2, h.2⟩

theorem consts_game : ∀ lb < 2, (consts lb).Game := by
  have : ∀ lb < 2, (consts lb).gameB = true := by decide +kernel
  exact fun lb h => Consts.game_of (this lb h)

end MeasureProof
