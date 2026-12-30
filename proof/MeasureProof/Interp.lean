import MeasureProof.Plane

/-! # The error of a polynomial through 5 nodes, in one direction

`fit_nodes` puts a polynomial through 5 nodes of a noise. `fault t s x` is how far this can be off along one direction, `e = D0 + D1` in the comment
at `OFF` in tile.c: the errors for the weights of all lattice lines together. `t` is the place of the middle node in its lattice cell, `s` the
distance between two nodes in lattice cells and `x` the place in nodes.

`gap_between`: from two places `t` it follows how large it can be in between. -/

namespace MeasureProof

/-- the Lagrange polynomials for the nodes -2, -1, 0, 1, 2 -/
def lag (k : Nat) (x : Rat) : Rat :=
  match k with
  | 0 => (x + 1) * x * (x - 1) * (x - 2) / 24
  | 1 => -((x + 2) * x * (x - 1) * (x - 2)) / 6
  | 2 => (x + 2) * (x + 1) * (x - 1) * (x - 2) / 4
  | 3 => -((x + 2) * (x + 1) * x * (x - 2)) / 6
  | 4 => (x + 2) * (x + 1) * x * (x - 1) / 24
  | _ => 0

theorem sum5 (f : Nat → Rat) : sum 5 f = f 0 + f 1 + f 2 + f 3 + f 4 := by
  show 0 + f 0 + f 1 + f 2 + f 3 + f 4 = _; grind
theorem sum4 (f : Nat → Rat) : sum 4 f = f 0 + f 1 + f 2 + f 3 := by
  show 0 + f 0 + f 1 + f 2 + f 3 = _; grind

theorem sum_lag (x : Rat) : (sum 5 fun k => lag k x) = 1 := by rw [sum5]; unfold lag; grind

/-- the polynomial for a function `g`, whose nodes are `s` apart, the middle one at `t` -/
def through (g : Rat → Rat) (t s x : Rat) : Rat := sum 5 fun k => g (t + s * ((k : Rat) - 2)) * lag k x
/-- how far it is off -/
def miss (g : Rat → Rat) (t s x : Rat) : Rat := g (t + s * x) - through g t s x

/-- the lattice lines from -1 to 2 -/
def fault (t s x : Rat) : Rat := sum 4 fun l => ab (miss (fun v => wt (v + 1 - l)) t s x) + ab (miss (fun v => xt (v + 1 - l)) t s x)

/-- the most that `fault` can be from being bent between two places -/
def bent (s x : Rat) : Rat := s * sum 5 fun k => ab (lag k x * (x - ((k : Rat) - 2)))

/-! ## The third derivatives of the weights -/

theorem Pe.val_total2 (a b : Pe) (x y : Rat) : Pe.total [a, b] x y = ab (a.val x y) + (ab (b.val x y) + 0) := rfl

/-- the slopes of `fade2` and of `xt2` on both sides of a lattice line, in one lattice cell -/
def third (t : Rat) : Rat := 60 * (1 - 6 * t + 6 * (t * t))

theorem fade2_slope (a b : Rat) (h : a ≤ b) : Slope a b fade2 third := by
  have i : Slope a b (fun u => u) fun _ => 1 := Slope.id
  have c := fun r => Slope.const (a := a) (b := b) r
  refine Slope.congr ((((c 60).mul i h).mul ((c 1).sub i h) h).mul ((c 1).sub ((c 2).mul i h) h) h) (fun u _ _ => rfl) fun u _ _ => ?_
  unfold third; grind

namespace Pe
def thirdP : Pe := (num 60 0 1).mul ((one.sub ((num 6 0 1).mul .x)).add ((num 6 0 1).mul (Pe.x.mul .x)))
def fade2P : Pe := (((num 60 0 1).mul .x).mul (one.sub .x)).mul (one.sub ((num 2 0 1).mul .x))
theorem val_third (x y : Rat) : thirdP.val x y = third x := by
  show (num 60 0 1).val x y * (one.val x y - (num 6 0 1).val x y * x + (num 6 0 1).val x y * (x * x)) = _
  rw [val_nat, val_nat, val_one]; rfl
theorem val_fade2 (x y : Rat) : fade2P.val x y = fade2 x := by
  show (num 60 0 1).val x y * x * (one.val x y - x) * (one.val x y - (num 2 0 1).val x y * x) = _
  rw [val_nat, val_nat, val_one]; rfl
end Pe

theorem third_check : Pe.small 64 64 61 1 14 6 0 [Pe.thirdP] = true ∧ Pe.small 64 64 61 1 14 6 0 [((Pe.num 3 0 1).mul Pe.fade2P).add (Pe.x.mul Pe.thirdP)] = true ∧
    Pe.small 64 64 61 1 14 6 0 [((Pe.num 3 0 1).mul Pe.fade2P).add ((Pe.x.sub Pe.one).mul Pe.thirdP)] = true := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

theorem third_le {t : Rat} (h0 : 0 ≤ t) (h1 : t ≤ 1) : ab (third t) ≤ 61 ∧ ab (3 * fade2 t + t * third t) ≤ 61 ∧ ab (3 * fade2 t + (t - 1) * third t) ≤ 61 := by
  have e64 : ((2 ^ 6 : Nat) : Rat) = 64 := rfl
  have e61 : ((61 : Nat) : Rat) / (1 : Nat) = 61 := by decide +kernel
  have e1 : ((2 ^ 0 : Nat) : Rat) = 1 := rfl
  have key : ∀ e : Pe, Pe.small 64 64 61 1 14 6 0 [e] = true → ab (e.val t 0) ≤ 61 := by
    intro e h
    have := Pe.small_spec h (x := t) (y := 0) h0 (by rw [e64]; grind) Rat.le_refl (by rw [e1]; grind)
    rw [e61] at this
    have e : Pe.total [e] t 0 = ab (e.val t 0) + 0 := rfl
    rw [e] at this; grind
  have a := key _ third_check.1; have b := key _ third_check.2.1; have c := key _ third_check.2.2
  rw [Pe.val_third] at a
  have eb : (((Pe.num 3 0 1).mul Pe.fade2P).add (Pe.x.mul Pe.thirdP)).val t 0 = 3 * fade2 t + t * third t := by
    show (Pe.num 3 0 1).val t 0 * Pe.fade2P.val t 0 + t * Pe.thirdP.val t 0 = _
    rw [Pe.val_nat, Pe.val_fade2, Pe.val_third]; rfl
  have ec : (((Pe.num 3 0 1).mul Pe.fade2P).add ((Pe.x.sub Pe.one).mul Pe.thirdP)).val t 0 = 3 * fade2 t + (t - 1) * third t := by
    show (Pe.num 3 0 1).val t 0 * Pe.fade2P.val t 0 + (t - Pe.one.val t 0) * Pe.thirdP.val t 0 = _
    rw [Pe.val_nat, Pe.val_fade2, Pe.val_third, Pe.val_one]; rfl
  rw [eb] at b; rw [ec] at c
  exact ⟨a, b, c⟩

/-- how much the second derivatives of all weights change together -/
def jump (u v : Rat) : Rat := sum 4 fun l => ab (wt2 (v + 1 - l) - wt2 (u + 1 - l)) + ab (xt2 (v + 1 - l) - xt2 (u + 1 - l))

theorem jump_via (u v w : Rat) : jump u w ≤ jump u v + jump v w := by
  unfold jump; rw [← sum_add]
  refine sum_le fun l _ => ?_
  have h : ∀ a b c : Rat, ab (c - a) ≤ ab (b - a) + ab (c - b) := fun a b c => by have := ab_add (b - a) (c - b); rwa [show b - a + (c - b) = c - a by grind] at this
  have := h (wt2 (u + 1 - l)) (wt2 (v + 1 - l)) (wt2 (w + 1 - l)); have := h (xt2 (u + 1 - l)) (xt2 (v + 1 - l)) (xt2 (w + 1 - l))
  grind

/-- in one lattice cell, from line `j - 1` to line `j` -/
theorem jump_cell {j : Nat} (hj : j < 3) {u v : Rat} (u0 : (j : Rat) ≤ u + 1) (u1 : u + 1 ≤ j + 1) (v0 : (j : Rat) ≤ v + 1) (v1 : v + 1 ≤ j + 1) (h : u ≤ v) :
    jump u v ≤ 244 * (v - u) := by
  unfold jump
  rw [sum_two (i := j) (by omega) fun k _ h1 h2 => ?_]
  · have nu := line_near u0 u1; have nv := line_near v0 v1
    have eu : u + 1 - ((j + 1 : Nat) : Rat) = u + 1 - j - 1 := by push_cast; grind
    have ev : v + 1 - ((j + 1 : Nat) : Rat) = v + 1 - j - 1 := by push_cast; grind
    unfold xt2
    rw [nu.2.1, nu.2.2.1, nu.2.2.2.2.1, nu.2.2.2.2.2, nv.2.1, nv.2.2.1, nv.2.2.2.2.1, nv.2.2.2.2.2, eu, ev]
    generalize hx : u + 1 - (j : Rat) = x at *; generalize hy : v + 1 - (j : Rat) = y at *
    have hxy : x ≤ y := by grind
    have x0 : 0 ≤ x := by grind
    have y1 : y ≤ 1 := by grind
    have e : v - u = y - x := by grind
    rw [e]
    have a := (fade2_slope x y hxy).change (L := 61) (fun t h1 h2 => (third_le (by grind) (by grind)).1) hxy
    have b := (((fade1_slope x y hxy).smul 2 hxy).add (Slope.id.mul (fade2_slope x y hxy) hxy)).change (L := 61) (fun t h1 h2 => by
      have := (third_le (t := t) (by grind) (by grind)).2.1
      rwa [show 2 * fade2 t + (1 * fade2 t + t * third t) = 3 * fade2 t + t * third t by grind]) hxy
    have c := (((fade1_slope x y hxy).smul 2 hxy).add ((Slope.id.sub (Slope.const 1) hxy).mul (fade2_slope x y hxy) hxy)).change (L := 61) (fun t h1 h2 => by
      have := (third_le (t := t) (by grind) (by grind)).2.2
      rwa [show 2 * fade2 t + ((1 - 0) * fade2 t + (t - 1) * third t) = 3 * fade2 t + (t - 1) * third t by grind]) hxy
    rw [show -fade2 y - -fade2 x = -(fade2 y - fade2 x) by grind, ab_neg,
      show 2 * -fade1 y + y * -fade2 y - (2 * -fade1 x + x * -fade2 x) = -(2 * fade1 y + y * fade2 y - (2 * fade1 x + x * fade2 x)) by grind, ab_neg]
    grind
  · have a := line_far u0 u1 h1 h2; have b := line_far v0 v1 h1 h2
    rw [a.2.2.1, a.2.2.2.2.2, b.2.2.1, b.2.2.2.2.2, show (0 : Rat) - 0 = 0 by grind, ab_zero]; grind

theorem jump_comm (u v : Rat) : jump u v = jump v u := by
  unfold jump; exact sum_congr fun l _ => by rw [ab_sub_comm, ab_sub_comm (xt2 (v + 1 - l))]

theorem jump_le {u v : Rat} (u0 : -1 ≤ u) (u1 : u ≤ 2) (v0 : -1 ≤ v) (v1 : v ≤ 2) : jump u v ≤ 244 * ab (v - u) := by
  have z0 : ((0 : Nat) : Rat) = 0 := rfl
  have z1 : ((1 : Nat) : Rat) = 1 := rfl
  have z2 : ((2 : Nat) : Rat) = 2 := rfl
  have up : ∀ {u v : Rat}, -1 ≤ u → u ≤ v → v ≤ 2 → jump u v ≤ 244 * (v - u) := by
    intro u v h1 h2 h3
    -- up to line 0, and from there up to line 1
    have a : ∀ {v}, u ≤ v → v ≤ 0 → jump u v ≤ 244 * (v - u) := fun h4 h5 => jump_cell (j := 0) (by omega) (by rw [z0]; grind) (by rw [z0]; grind) (by rw [z0]; grind) (by rw [z0]; grind) h4
    have b : ∀ {u v}, 0 ≤ u → u ≤ v → v ≤ 1 → jump u v ≤ 244 * (v - u) := fun h4 h5 h6 => jump_cell (j := 1) (by omega) (by rw [z1]; grind) (by rw [z1]; grind) (by rw [z1]; grind) (by rw [z1]; grind) h5
    have c : ∀ {u v}, 1 ≤ u → u ≤ v → v ≤ 2 → jump u v ≤ 244 * (v - u) := fun h4 h5 h6 => jump_cell (j := 2) (by omega) (by rw [z2]; grind) (by rw [z2]; grind) (by rw [z2]; grind) (by rw [z2]; grind) h5
    have d : ∀ {u v}, 0 ≤ u → u ≤ v → v ≤ 2 → jump u v ≤ 244 * (v - u) := by
      intro u v h4 h5 h6
      rcases Rat.le_total (a := v) (b := 1) with h | h
      · exact b h4 h5 h
      · rcases Rat.le_total (a := u) (b := 1) with h' | h'
        · have := jump_via u 1 v; have := b h4 h' Rat.le_refl; have := c Rat.le_refl h h6; grind
        · exact c h' h5 h6
    rcases Rat.le_total (a := v) (b := 0) with h | h
    · exact a h2 h
    · rcases Rat.le_total (a := u) (b := 0) with h' | h'
      · have := jump_via u 0 v; have := a h' Rat.le_refl; have := d Rat.le_refl h h3; grind
      · exact d h' h2 h3
  rcases Rat.le_total (a := u) (b := v) with h | h
  · rw [ab_of_nonneg (by grind)]; exact up u0 h v1
  · rw [jump_comm, ab_of_nonpos (by grind)]; have := up v0 h u1; grind

/-! ## Between two places -/

/-- a function whose slope never falls faster than `K` is at most this much over its two ends -/
theorem below_ends {a b K : Rat} {f f' f'' : Rat → Rat} (hf : Slope a b f f') (hf' : Slope a b f' f'') (hK : ∀ u, a ≤ u → u ≤ b → -K ≤ f'' u) {m : Rat}
    (ha : f a ≤ m) (hb : f b ≤ m) (hk : 0 ≤ K) {x : Rat} (h0 : a ≤ x) (h1 : x ≤ b) : f x ≤ m + K * ((b - a) * (b - a)) / 8 := by
  have hab : a ≤ b := Rat.le_trans h0 h1
  -- with a parabola added the slope never falls
  have i : Slope a b (fun u => u) fun _ => 1 := Slope.id
  have q : Slope a b (fun u => f u + K / 2 * ((u - a) * (u - b))) fun u => f' u + K / 2 * ((u - a) + (u - b)) :=
    (hf.add (((i.sub (Slope.const a) hab).mul (i.sub (Slope.const b) hab) hab).smul (K / 2) hab)).congr (fun _ _ _ => rfl) fun u _ _ => by grind
  have q' : Slope a b (fun u => f' u + K / 2 * ((u - a) + (u - b))) fun u => f'' u + K / 2 * 2 :=
    (hf'.add (((i.sub (Slope.const a) hab).add (i.sub (Slope.const b) hab)).smul (K / 2) hab)).congr (fun _ _ _ => rfl) fun u _ _ => by grind
  have up : ∀ {u v}, a ≤ u → u ≤ v → v ≤ b → f' u + K / 2 * ((u - a) + (u - b)) ≤ f' v + K / 2 * ((v - a) + (v - b)) := by
    intro u v h2 h3 h4
    have := ((q'.part h2 h4).smul (-1) h3).rise (L := 0) (fun t h5 h6 => by have := hK t (by grind) (by grind); grind) h3
    grind
  have mid : (x - a) * (b - x) ≤ (b - a) * (b - a) / 4 := by have := sq_nonneg ((x - a) - (b - x)); grind
  have mid' := Rat.mul_le_mul_of_nonneg_left mid (show 0 ≤ K / 2 by grind)
  rcases Rat.le_total (a := f' x + K / 2 * ((x - a) + (x - b))) (b := 0) with h | h
  · -- it only falls up to x
    have := (q.part Rat.le_refl h1).rise (L := 0) (fun t h5 h6 => by have := up h5 h6 h1; grind) h0
    grind
  · have := ((q.part h0 Rat.le_refl).smul (-1) h1).rise (L := 0) (fun t h5 h6 => by have := up h0 h5 h6; grind) h1
    grind

/-- the sign that makes it positive -/
def sg (x : Rat) : Rat := if 0 ≤ x then 1 else -1
theorem sg_mul (x : Rat) : sg x * x = ab x := by unfold sg ab; split <;> grind
theorem sg_le (x y : Rat) : sg x * y ≤ ab y := by unfold sg; have := le_ab y; have := neg_le_ab y; split <;> grind

theorem Slope.sum (n : Nat) {a b : Rat} {F F' : Nat → Rat → Rat} (h : ∀ i < n, Slope a b (F i) (F' i)) :
    Slope a b (fun t => MeasureProof.sum n fun i => F i t) fun t => MeasureProof.sum n fun i => F' i t := by
  induction n with
  | zero => exact Slope.const 0
  | succ n ih => exact (ih fun i hi => h i (by omega)).add (h n (by omega))

theorem Slope.move {f f' : Rat → Rat} (hs : ∀ {a b : Rat}, a ≤ b → Slope a b f f') (p : Rat) {a b : Rat} (h : a ≤ b) : Slope a b (fun t => f (t + p)) fun t => f' (t + p) :=
  ((hs (a := a + p) (b := b + p) (by grind)).affine (p := p) (q := 1) fun u h1 h2 => by grind).congr
    (fun u _ _ => by rw [show p + 1 * u = u + p by grind]) fun u _ _ => by rw [show p + 1 * u = u + p by grind, Rat.one_mul]

theorem miss_slope {g g' : Rat → Rat} (hs : ∀ {a b : Rat}, a ≤ b → Slope a b g g') (s x : Rat) {a b : Rat} (h : a ≤ b) :
    Slope a b (fun t => miss g t s x) fun t => miss g' t s x := by
  unfold miss through
  refine (Slope.move hs (s * x) h).sub (Slope.sum 5 fun k _ => ?_) h
  exact ((Slope.move hs (s * ((k : Rat) - 2)) h).mul (Slope.const (lag k x)) h).congr (fun _ _ _ => rfl) fun u _ _ => by grind

/-- **Between two places, `fault` is at most the larger one of both and this** -/
theorem gap_between {a b s x m : Rat} (h0 : -(1 / 4) ≤ a) (h1 : b ≤ 5 / 4) (s0 : 0 ≤ s) (s1 : s ≤ 3 / 8) (x0 : -2 ≤ x) (x1 : x ≤ 2)
    (ha : fault a s x ≤ m) (hb : fault b s x ≤ m) {t : Rat} (ht : a ≤ t) (ht' : t ≤ b) : fault t s x ≤ m + 244 * bent s x * ((b - a) * (b - a)) / 8 := by
  have hab : a ≤ b := Rat.le_trans ht ht'
  let e0 := fun l : Nat => sg (miss (fun v => wt (v + 1 - l)) t s x)
  let e1 := fun l : Nat => sg (miss (fun v => xt (v + 1 - l)) t s x)
  let G := fun (g h : Rat → Rat) (u : Rat) => sum 4 fun l => e0 l * miss (fun v => g (v + 1 - l)) u s x + e1 l * miss (fun v => h (v + 1 - l)) u s x
  have sl : ∀ {g g' h h' : Rat → Rat}, (∀ {a b : Rat}, a ≤ b → Slope a b g g') → (∀ {a b : Rat}, a ≤ b → Slope a b h h') → Slope a b (G g h) (G g' h') := by
    intro g g' h h' hg hh
    have mv : ∀ {f f' : Rat → Rat}, (∀ {a b : Rat}, a ≤ b → Slope a b f f') → ∀ (l : Nat) {a b : Rat}, a ≤ b → Slope a b (fun v => f (v + 1 - l)) fun v => f' (v + 1 - l) := by
      intro f f' hf l a b hab
      exact (Slope.move hf (1 - l) hab).congr (fun u _ _ => by rw [show u + (1 - (l : Rat)) = u + 1 - l by grind]) fun u _ _ => by rw [show u + (1 - (l : Rat)) = u + 1 - l by grind]
    exact Slope.sum 4 fun l _ => ((miss_slope (mv hg l) s x hab).smul (e0 l) hab).add ((miss_slope (mv hh l) s x hab).smul (e1 l) hab)
  have top : G wt xt t = fault t s x := sum_congr fun l _ => by show sg _ * _ + sg _ * _ = _; rw [sg_mul, sg_mul]
  have low : ∀ u, G wt xt u ≤ fault u s x := fun u => sum_le fun l _ => by
    have := sg_le (miss (fun v => wt (v + 1 - l)) t s x) (miss (fun v => wt (v + 1 - l)) u s x)
    have := sg_le (miss (fun v => xt (v + 1 - l)) t s x) (miss (fun v => xt (v + 1 - l)) u s x)
    show sg _ * _ + sg _ * _ ≤ _; grind
  have bent0 : 0 ≤ bent s x := Rat.mul_nonneg s0 (sum_nonneg fun k _ => ab_nonneg _)
  rw [← top]
  refine below_ends (sl wt_slope xt_slope) (sl wt1_slope xt1_slope) (K := 244 * bent s x) (fun u hu hu' => ?_) (Rat.le_trans (low a) ha) (Rat.le_trans (low b) hb) (by grind) ht ht'
  -- the second derivative
  have inside : ∀ y, -2 ≤ y → y ≤ 2 → -1 ≤ u + s * y ∧ u + s * y ≤ 2 := by
    intro y y0 y1
    have := Rat.mul_nonneg s0 (show 0 ≤ 2 - y by grind); have := Rat.mul_nonneg s0 (show 0 ≤ y + 2 by grind)
    constructor <;> grind
  have key : ∀ g : Rat → Rat, miss g u s x = sum 5 fun k => lag k x * (g (u + s * x) - g (u + s * ((k : Rat) - 2))) := by
    intro g; unfold miss through
    have := sum_lag x
    have e : g (u + s * x) = sum 5 fun k => lag k x * g (u + s * x) := by rw [sum_mul_right, this]; grind
    conv => lhs; rw [e]
    rw [← sum_sub]; exact sum_congr fun k _ => by grind
  have h2 : ab (G wt2 xt2 u) ≤ sum 5 fun k => ab (lag k x) * jump (u + s * ((k : Rat) - 2)) (u + s * x) := by
    have e : G wt2 xt2 u = sum 5 fun k => lag k x * sum 4 fun l =>
        e0 l * (wt2 (u + s * x + 1 - l) - wt2 (u + s * ((k : Rat) - 2) + 1 - l)) + e1 l * (xt2 (u + s * x + 1 - l) - xt2 (u + s * ((k : Rat) - 2) + 1 - l)) := by
      show (sum 4 fun l => _) = _
      simp only [key]
      simp only [← sum_mul, ← sum_add]
      rw [sum_comm]
      exact sum_congr fun k _ => sum_congr fun l _ => by grind
    rw [e]
    refine Rat.le_trans (ab_sum _ _) (sum_le fun k _ => ?_)
    rw [ab_mul]
    refine Rat.mul_le_mul_of_nonneg_left (Rat.le_trans (ab_sum _ _) (sum_le fun l _ => ?_)) (ab_nonneg _)
    have one : ∀ y : Rat, ab (sg y) = 1 := fun y => by unfold sg; split <;> unfold ab <;> grind
    have t0 := ab_add (e0 l * (wt2 (u + s * x + 1 - l) - wt2 (u + s * ((k : Rat) - 2) + 1 - l))) (e1 l * (xt2 (u + s * x + 1 - l) - xt2 (u + s * ((k : Rat) - 2) + 1 - l)))
    rw [ab_mul, ab_mul, show ab (e0 l) = 1 from one _, show ab (e1 l) = 1 from one _] at t0
    grind
  have h3 : (sum 5 fun k => ab (lag k x) * jump (u + s * ((k : Rat) - 2)) (u + s * x)) ≤ 244 * bent s x := by
    unfold bent; rw [← sum_mul, ← sum_mul]
    refine sum_le fun k hk => ?_
    have k0 : (0 : Rat) ≤ k := by exact_mod_cast Nat.zero_le k
    have k4 : (k : Rat) ≤ 4 := by exact_mod_cast (by omega : k ≤ 4)
    have a := inside ((k : Rat) - 2) (by grind) (by grind); have b := inside x x0 x1
    have := Rat.mul_le_mul_of_nonneg_left (jump_le a.1 a.2 b.1 b.2) (ab_nonneg (lag k x))
    rw [show u + s * x - (u + s * ((k : Rat) - 2)) = s * (x - ((k : Rat) - 2)) by grind, ab_mul_nonneg s0] at this
    rw [ab_mul]; grind
  have := neg_le_ab (G wt2 xt2 u); grind

end MeasureProof
