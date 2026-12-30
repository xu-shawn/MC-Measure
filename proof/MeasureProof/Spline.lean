import MeasureProof.Quint
import MeasureProof.Land

/-! # The terrain's splines

`spline` is `getSplinef` of cubiomes, and `Sub.at` the same without rounding. For the ridges `pieceOf` gives the polynomials that this is made of, and
`slopes` finds out how steep they can be. The numbers are in Land.lean. -/

namespace MeasureProof

/-! ## Polynomials -/

/-- a polynomial, the constant first -/
def pval : List Rat → Rat → Rat
  | [], _ => 0
  | c :: p, x => c + x * pval p x
def padd : List Rat → List Rat → List Rat
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: padd p q
def pscale (c : Rat) (p : List Rat) : List Rat := p.map (c * ·)
def pmul : List Rat → List Rat → List Rat
  | [], _ => []
  | a :: p, q => padd (pscale a q) (0 :: pmul p q)

theorem pval_add (x : Rat) : ∀ p q : List Rat, pval (padd p q) x = pval p x + pval q x
  | [], q => by show pval q x = 0 + _; grind
  | a :: p, [] => by show pval (a :: p) x = _ + 0; grind
  | a :: p, b :: q => by show a + b + x * pval (padd p q) x = a + x * pval p x + (b + x * pval q x); rw [pval_add x p q]; grind
theorem pval_scale (c x : Rat) : ∀ p : List Rat, pval (pscale c p) x = c * pval p x
  | [] => by show (0 : Rat) = c * 0; grind
  | a :: p => by show c * a + x * pval (pscale c p) x = c * (a + x * pval p x); rw [pval_scale c x p]; grind
theorem pval_mul (x : Rat) (q : List Rat) : ∀ p : List Rat, pval (pmul p q) x = pval p x * pval q x
  | [] => by show (0 : Rat) = 0 * _; grind
  | a :: p => by
    show pval (padd (pscale a q) (0 :: pmul p q)) x = (a + x * pval p x) * pval q x
    rw [pval_add, pval_scale]; show _ + (0 + x * pval (pmul p q) x) = _; rw [pval_mul x q p]; grind
theorem pval_one (c x : Rat) : pval [c] x = c := by show c + x * 0 = c; grind
theorem pval_two (c d x : Rat) : pval [c, d] x = c + d * x := by show c + x * (d + x * 0) = _; grind

/-- a polynomial of `a + w y` -/
def pcomp (a w : Rat) : List Rat → List Rat
  | [] => []
  | c :: p => padd [c] (pmul [a, w] (pcomp a w p))
theorem pval_comp (a w y : Rat) : ∀ p : List Rat, pval (pcomp a w p) y = pval p (a + w * y)
  | [] => rfl
  | c :: p => by show pval (padd [c] (pmul [a, w] (pcomp a w p))) y = c + (a + w * y) * pval p (a + w * y); rw [pval_add, pval_mul, pval_one, pval_two, pval_comp a w y p]

theorem pval_zero {p : List Rat} (h : p.all (· == 0) = true) (x : Rat) : pval p x = 0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    show a + x * pval p x = 0; rw [h.1, ih h.2]; grind

/-! ## How steep a polynomial is -/

/-- de Casteljau's way to a value of the polynomial of degree `n` with the control points `b` -/
def bern : Nat → (Nat → Rat) → Rat → Rat
  | 0, b, _ => b 0
  | n + 1, b, y => (1 - y) * bern n b y + y * bern n (fun k => b (k + 1)) y
theorem bern_succ (n : Nat) (b : Nat → Rat) (y : Rat) : bern (n + 1) b y = (1 - y) * bern n b y + y * bern n (fun k => b (k + 1)) y := rfl
/-- the same as a polynomial -/
def bernP : Nat → (Nat → Rat) → List Rat
  | 0, b => [b 0]
  | n + 1, b => padd (pmul [1, -1] (bernP n b)) (pmul [0, 1] (bernP n fun k => b (k + 1)))

theorem pval_bernP (y : Rat) : ∀ (n : Nat) (b : Nat → Rat), pval (bernP n b) y = bern n b y
  | 0, b => pval_one _ _
  | n + 1, b => by
    show pval (padd (pmul [1, -1] (bernP n b)) (pmul [0, 1] (bernP n fun k => b (k + 1)))) y = _
    rw [pval_add, pval_mul, pval_mul, pval_two, pval_two, pval_bernP y n, pval_bernP y n, bern_succ]; grind

theorem not_neg {n z : Rat} (hn : 0 < n) (h : 0 ≤ n * z) : 0 ≤ z := Rat.le_of_mul_le_mul_left (c := n) (by rwa [Rat.mul_zero]) hn

theorem step_up {b c k z : Rat} (h : 0 ≤ c - b + z) : b + k * z ≤ c + (k + 1) * z := by grind

theorem bern_mono {y : Rat} (h0 : 0 ≤ y) (h1 : y ≤ 1) : ∀ (n : Nat) {b c : Nat → Rat}, (∀ k ≤ n, b k ≤ c k) → bern n b y ≤ bern n c y
  | 0, _, _, h => h 0 (Nat.le_refl _)
  | n + 1, _, _, h => add_le (Rat.mul_le_mul_of_nonneg_left (bern_mono h0 h1 n fun k hk => h k (by omega)) (by grind)) (Rat.mul_le_mul_of_nonneg_left (bern_mono h0 h1 n fun k hk => h (k + 1) (by omega)) h0)

/-- control points that go up make a polynomial that goes up -/
theorem bern_up {x y : Rat} (h0 : 0 ≤ x) (h : x ≤ y) (h1 : y ≤ 1) : ∀ (n : Nat) {b : Nat → Rat}, (∀ k < n, b k ≤ b (k + 1)) → bern n b x ≤ bern n b y
  | 0, _, _ => Rat.le_refl
  | n + 1, b, hb => by
    have a := bern_up h0 h h1 n (b := b) fun k hk => hb k (by omega)
    have c := bern_up h0 h h1 n (b := fun k => b (k + 1)) fun k hk => hb (k + 1) (by omega)
    have d := bern_mono h0 (Rat.le_trans h h1) n (b := b) (c := fun k => b (k + 1)) fun k hk => hb k (by omega)
    rw [bern_succ, bern_succ]
    have e := Rat.mul_le_mul_of_nonneg_left a (show 0 ≤ 1 - y by grind); have f := Rat.mul_le_mul_of_nonneg_left c (show 0 ≤ y by grind)
    have g := Rat.mul_le_mul_of_nonneg_left d (show 0 ≤ y - x by grind)
    clear a c d hb
    generalize bern n b x = P at *; generalize bern n b y = R at *; generalize bern n (fun k => b (k + 1)) x = Q at *; generalize bern n (fun k => b (k + 1)) y = S at *
    grind

theorem bern_neg (y : Rat) : ∀ (n : Nat) (b : Nat → Rat), bern n (fun k => -b k) y = -bern n b y
  | 0, _ => rfl
  | n + 1, b => by rw [bern_succ, bern_succ, bern_neg y n b, bern_neg y n fun k => b (k + 1)]; grind

theorem bern_add (y : Rat) : ∀ (n : Nat) (b : Nat → Rat) (A : Rat), bern n (fun k => b k + k * A) y = bern n b y + n * A * y
  | 0, b, A => by show b 0 + ((0 : Nat) : Rat) * A = b 0 + ((0 : Nat) : Rat) * A * y; rw [show ((0 : Nat) : Rat) = 0 from rfl]; grind
  | n + 1, b, A => by
    rw [bern_succ, bern_succ]
    have : (fun k => b (k + 1) + ((k + 1 : Nat) : Rat) * A) = fun k => (fun k => b (k + 1) + A) k + k * A := by funext k; dsimp only; push_cast; grind
    have s : ∀ (n : Nat) (b : Nat → Rat), bern n (fun k => b k + A) y = bern n b y + A := by
      intro n
      induction n with
      | zero => intro b; rfl
      | succ n ih => intro b; rw [bern_succ, bern_succ, ih, ih]; grind
    rw [this, bern_add y n b A, bern_add y n _ A, s]; push_cast; grind

/-- between `l` and `r`, `f` goes up by at least `A` and at most `B` times the way -/
def Climbs (f : Rat → Rat) (A B l r : Rat) : Prop := ∀ x y, l ≤ x → x ≤ y → y ≤ r → A * (y - x) ≤ f y - f x ∧ f y - f x ≤ B * (y - x)

theorem Climbs.join {f : Rat → Rat} {A B l m r : Rat} (h : Climbs f A B l m) (k : Climbs f A B m r) : Climbs f A B l r := by
  intro x y h1 h2 h3
  rcases Rat.le_total (a := y) (b := m) with h4 | h4
  · exact h x y h1 h2 h4
  rcases Rat.le_total (a := m) (b := x) with h5 | h5
  · exact k x y h5 h2 h3
  · have a := h x m h1 h5 Rat.le_refl; have b := k m y Rat.le_refl h4 h3
    constructor <;> grind

theorem Climbs.weak {f : Rat → Rat} {A B C D l r : Rat} (h : Climbs f A B l r) (h1 : C ≤ A) (h2 : B ≤ D) : Climbs f C D l r := by
  intro x y a b c
  have := h x y a b c
  have := Rat.mul_le_mul_of_nonneg_right h1 (show 0 ≤ y - x by grind); have := Rat.mul_le_mul_of_nonneg_right h2 (show 0 ≤ y - x by grind)
  constructor <;> grind

/-- the control points of a polynomial of degree `n` on 0..1 -/
def controls (n : Nat) (q : List Rat) (k : Nat) : Rat :=
  (List.range (k + 1)).foldl (fun s j => s + (choose k j : Rat) / (choose n j : Rat) * q.getD j 0) 0
where choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

/-- does the polynomial `P` of `x - x0` go up by `A` to `B` everywhere from `l` to `r`? -/
def steady (P : List Rat) (x0 A B l r : Rat) : Bool :=
  let n := P.length - 1
  let q := pcomp (l - x0) (r - l) P
  let b := (List.range (n + 1)).map (controls n q)
  decide (0 < n) && decide (l < r) && (padd (bernP n fun k => b.getD k 0) (pscale (-1) q)).all (· == 0) &&
    (List.range n).all fun k => decide (A * (r - l) ≤ n * (b.getD (k + 1) 0 - b.getD k 0)) && decide (n * (b.getD (k + 1) 0 - b.getD k 0) ≤ B * (r - l))

theorem steady_spec {P : List Rat} {x0 A B l r : Rat} (h : steady P x0 A B l r = true) : Climbs (fun x => pval P (x - x0)) A B l r := by
  unfold steady at h
  dsimp only at h
  generalize (List.range (P.length - 1 + 1)).map (controls (P.length - 1) (pcomp (l - x0) (r - l) P)) = b at h
  generalize hnn : P.length - 1 = n at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
  rw [List.all_eq_true] at h3
  have w : 0 < r - l := by grind
  have same : ∀ y, bern n (fun k => b.getD k 0) y = pval P (l - x0 + (r - l) * y) := by
    intro y
    have := pval_zero h2 y
    rw [pval_add, pval_scale, pval_bernP, pval_comp] at this; grind
  have cancel : ∀ z : Rat, z / (r - l) * (r - l) = z := fun z => Rat.div_mul_cancel (by grind)
  intro x y hx hxy hy
  have ex : ∀ z, pval P (z - x0) = bern n (fun k => b.getD k 0) ((z - l) / (r - l)) := by
    intro z; rw [same, Rat.mul_comm (r - l), cancel]; congr 1; grind
  have pos : ∀ {z : Rat}, 0 ≤ z → 0 ≤ z / (r - l) := fun h => by rw [Rat.div_def]; exact Rat.mul_nonneg h (Rat.le_of_lt (Rat.inv_pos.2 w))
  have X0 := pos (show 0 ≤ x - l by grind)
  have XY : (x - l) / (r - l) ≤ (y - l) / (r - l) := Rat.le_of_mul_le_mul_right (by rw [cancel, cancel]; grind) w
  have Y1 : (y - l) / (r - l) ≤ 1 := Rat.le_of_mul_le_mul_right (by rw [cancel]; grind) w
  have way : ∀ C : Rat, C * (r - l) * ((y - l) / (r - l)) - C * (r - l) * ((x - l) / (r - l)) = C * (y - x) := by
    intro C
    have a := cancel (y - l); have b := cancel (x - l)
    generalize (y - l) / (r - l) = Y at *; generalize (x - l) / (r - l) = X at *
    rw [show C * (r - l) * Y - C * (r - l) * X = C * (Y * (r - l) - X * (r - l)) by grind, a, b]; grind
  have key : ∀ k < n, A * (r - l) ≤ n * (b.getD (k + 1) 0 - b.getD k 0) ∧ n * (b.getD (k + 1) 0 - b.getD k 0) ≤ B * (r - l) := by
    intro k hk
    have := h3 k (List.mem_range.2 hk)
    rwa [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at this
  dsimp only
  rw [ex, ex]
  generalize (y - l) / (r - l) = Y at *; generalize (x - l) / (r - l) = X at *
  have N : (0 : Rat) < n := by exact_mod_cast h0
  have share : ∀ z : Rat, n * (z / n) = z := fun z => by rw [Rat.mul_comm]; exact Rat.div_mul_cancel (by grind)
  constructor
  · have := bern_up X0 XY Y1 n (b := fun k => b.getD k 0 + k * (-(A * (r - l)) / n)) fun k hk => by
      have a := (key k hk).1; have b1 := share (-(A * (r - l)))
      push_cast
      generalize -(A * (r - l)) / (n : Rat) = z at *
      have : (0 : Rat) ≤ n * (b.getD (k + 1) 0 - b.getD k 0 + z) := by rw [Rat.mul_add, b1]; grind
      exact step_up (by have := not_neg N this; grind)
    rw [bern_add, bern_add, share] at this
    have := way A; grind
  · have := bern_up X0 XY Y1 n (b := fun k => -b.getD k 0 + k * (B * (r - l) / n)) fun k hk => by
      have a := (key k hk).2; have b1 := share (B * (r - l))
      push_cast
      generalize B * (r - l) / (n : Rat) = z at *
      have : (0 : Rat) ≤ n * (z - (b.getD (k + 1) 0 - b.getD k 0)) := by rw [Rat.sub_eq_add_neg, Rat.mul_add, b1]; grind
      exact step_up (by have := not_neg N this; grind)
    rw [bern_add, bern_add, share, bern_neg, bern_neg] at this
    have := way B; grind

end MeasureProof
