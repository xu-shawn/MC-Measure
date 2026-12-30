import MeasureProof.Reals

/-! # The largest value of polynomials in a rectangle

`decide +kernel` runs `under` here: it finds an upper limit for a sum of absolute values of polynomials in `x` and `y`, for all fractions
`x` and `y` in a rectangle. The kernel of Lean is only fast with natural numbers, so a polynomial is a difference of two with natural
coefficients, over a common denominator.

A polynomial is moved so that the rectangle starts at 0, then the coefficients over 0 at its far end are the most it can be. If
that is too much the rectangle is cut in two. As soon as a polynomial has the same sign in a whole rectangle, it is added to one that
collects all of those. -/

namespace MeasureProof

/-- the coefficients of 1, y, y^2, ... and lists of these for 1, x, x^2, ... -/
abbrev Co := List Nat
abbrev Co2 := List Co

noncomputable def ev (p : Co) (y : Rat) : Rat := List.rec 0 (fun (c : Nat) _ r => c + y * r) p
noncomputable def ev2 (p : Co2) (x y : Rat) : Rat := List.rec 0 (fun c _ r => ev c y + x * r) p

theorem ev_nil (y : Rat) : ev [] y = 0 := rfl
theorem ev_cons (c : Nat) (p : Co) (y : Rat) : ev (c :: p) y = c + y * ev p y := rfl
theorem ev2_nil (x y : Rat) : ev2 [] x y = 0 := rfl
theorem ev2_cons (c : Co) (p : Co2) (x y : Rat) : ev2 (c :: p) x y = ev c y + x * ev2 p x y := rfl

/-! ## Adding and multiplying -/

noncomputable def add1 (p : Co) : Co → Co :=
  List.rec (motive := fun _ => Co → Co) (fun q => q) (fun c p r q => List.rec (c :: p) (fun d q' _ => Nat.add c d :: r q') q) p

noncomputable def add2 (p : Co2) : Co2 → Co2 :=
  List.rec (motive := fun _ => Co2 → Co2) (fun q => q) (fun c p r q => List.rec (c :: p) (fun d q' _ => add1 c d :: r q') q) p

noncomputable def smul1 (k : Nat) (p : Co) : Co := List.rec [] (fun c _ r => Nat.mul k c :: r) p
noncomputable def smul2 (k : Nat) (p : Co2) : Co2 := List.rec [] (fun c _ r => smul1 k c :: r) p
noncomputable def mul1 (p q : Co) : Co := List.rec [] (fun c _ r => add1 (smul1 c q) (0 :: r)) p
/-- times a polynomial in y -/
noncomputable def mulY (p : Co) (q : Co2) : Co2 := List.rec [] (fun c _ r => mul1 p c :: r) q
noncomputable def mul2 (p q : Co2) : Co2 := List.rec [] (fun c _ r => add2 (mulY c q) ([] :: r)) p

theorem ev_add1 (y : Rat) : ∀ p q : Co, ev (add1 p q) y = ev p y + ev q y := by
  intro p
  induction p with
  | nil => intro q; show ev q y = 0 + ev q y; grind
  | cons c p ih =>
    intro q
    cases q with
    | nil => show ev (c :: p) y = ev (c :: p) y + 0; grind
    | cons d q =>
      show ((c + d : Nat) : Rat) + y * ev (add1 p q) y = (c + y * ev p y) + (d + y * ev q y)
      rw [ih]; push_cast; grind

theorem ev_smul1 (k : Nat) (y : Rat) : ∀ p : Co, ev (smul1 k p) y = k * ev p y := by
  intro p
  induction p with
  | nil => show (0 : Rat) = k * 0; grind
  | cons c p ih =>
    show ((k * c : Nat) : Rat) + y * ev (smul1 k p) y = k * (c + y * ev p y)
    rw [ih]; push_cast; grind

theorem ev_mul1 (y : Rat) (q : Co) : ∀ p : Co, ev (mul1 p q) y = ev p y * ev q y := by
  intro p
  induction p with
  | nil => show (0 : Rat) = 0 * ev q y; grind
  | cons c p ih =>
    show ev (add1 (smul1 c q) (0 :: mul1 p q)) y = (c + y * ev p y) * ev q y
    rw [ev_add1, ev_smul1, ev_cons, ih]; push_cast; grind

theorem ev2_add2 (x y : Rat) : ∀ p q : Co2, ev2 (add2 p q) x y = ev2 p x y + ev2 q x y := by
  intro p
  induction p with
  | nil => intro q; show ev2 q x y = 0 + ev2 q x y; grind
  | cons c p ih =>
    intro q
    cases q with
    | nil => show ev2 (c :: p) x y = ev2 (c :: p) x y + 0; grind
    | cons d q =>
      show ev (add1 c d) y + x * ev2 (add2 p q) x y = (ev c y + x * ev2 p x y) + (ev d y + x * ev2 q x y)
      rw [ih, ev_add1]; grind

theorem ev2_smul2 (k : Nat) (x y : Rat) : ∀ p : Co2, ev2 (smul2 k p) x y = k * ev2 p x y := by
  intro p
  induction p with
  | nil => show (0 : Rat) = k * 0; grind
  | cons c p ih =>
    show ev (smul1 k c) y + x * ev2 (smul2 k p) x y = k * (ev c y + x * ev2 p x y)
    rw [ih, ev_smul1]; grind

theorem ev2_mulY (c : Co) (x y : Rat) : ∀ q : Co2, ev2 (mulY c q) x y = ev c y * ev2 q x y := by
  intro q
  induction q with
  | nil => show (0 : Rat) = ev c y * 0; grind
  | cons d q ih =>
    show ev (mul1 c d) y + x * ev2 (mulY c q) x y = ev c y * (ev d y + x * ev2 q x y)
    rw [ih, ev_mul1]; grind

theorem ev2_mul2 (x y : Rat) (q : Co2) : ∀ p : Co2, ev2 (mul2 p q) x y = ev2 p x y * ev2 q x y := by
  intro p
  induction p with
  | nil => show (0 : Rat) = 0 * ev2 q x y; grind
  | cons c p ih =>
    show ev2 (add2 (mulY c q) ([] :: mul2 p q)) x y = (ev c y + x * ev2 p x y) * ev2 q x y
    rw [ev2_add2, ev2_mulY, ev2_cons, ih, ev_nil]; grind

/-! ## Moving -/

/-- `c + (a + y) q` -/
noncomputable def step1 (a c : Nat) (q : Co) : Co :=
  List.rec (motive := fun _ => Nat → Co) (fun c => [c]) (fun b _ r c => Nat.add c (Nat.mul a b) :: r b) q c
/-- `p (a + y)` -/
noncomputable def shiftY (a : Nat) (p : Co) : Co := List.rec [] (fun c _ r => step1 a c r) p

noncomputable def step2 (a : Nat) (c : Co) (q : Co2) : Co2 :=
  List.rec (motive := fun _ => Co → Co2) (fun c => [c]) (fun b _ r c => add1 c (smul1 a b) :: r b) q c
/-- `p (a + x) y` and `p x (a + y)` -/
noncomputable def shiftX2 (a : Nat) (p : Co2) : Co2 := List.rec [] (fun c _ r => step2 a c r) p
noncomputable def shiftY2 (a : Nat) (p : Co2) : Co2 := List.rec [] (fun c _ r => shiftY a c :: r) p

theorem ev_step1 (a : Nat) (y : Rat) : ∀ (q : Co) (c : Nat), ev (step1 a c q) y = c + (a + y) * ev q y := by
  intro q
  induction q with
  | nil => intro c; show (c : Rat) + y * 0 = c + (a + y) * 0; grind
  | cons b q ih =>
    intro c
    show ((c + a * b : Nat) : Rat) + y * ev (step1 a b q) y = c + (a + y) * (b + y * ev q y)
    rw [ih]; push_cast; grind

theorem ev_shiftY (a : Nat) (y : Rat) : ∀ p : Co, ev (shiftY a p) y = ev p (a + y) := by
  intro p
  induction p with
  | nil => rfl
  | cons c p ih => show ev (step1 a c (shiftY a p)) y = c + (a + y) * ev p (a + y); rw [ev_step1, ih]

theorem ev2_step2 (a : Nat) (x y : Rat) : ∀ (q : Co2) (c : Co), ev2 (step2 a c q) x y = ev c y + (a + x) * ev2 q x y := by
  intro q
  induction q with
  | nil => intro c; show ev c y + x * 0 = ev c y + (a + x) * 0; grind
  | cons b q ih =>
    intro c
    show ev (add1 c (smul1 a b)) y + x * ev2 (step2 a b q) x y = ev c y + (a + x) * (ev b y + x * ev2 q x y)
    rw [ih, ev_add1, ev_smul1]; grind

theorem ev2_shiftX (a : Nat) (x y : Rat) : ∀ p : Co2, ev2 (shiftX2 a p) x y = ev2 p (a + x) y := by
  intro p
  induction p with
  | nil => rfl
  | cons c p ih => show ev2 (step2 a c (shiftX2 a p)) x y = ev c y + (a + x) * ev2 p (a + x) y; rw [ev2_step2, ih]

theorem ev2_shiftY (a : Nat) (x y : Rat) : ∀ p : Co2, ev2 (shiftY2 a p) x y = ev2 p x (a + y) := by
  intro p
  induction p with
  | nil => rfl
  | cons c p ih => show ev (shiftY a c) y + x * ev2 (shiftY2 a p) x y = ev c (a + y) + x * ev2 p x (a + y); rw [ev_shiftY, ih]

/-! ## The most that a difference can be -/

/-- for `y` up to `k`: `p` minus `q`, each coefficient only if it is over 0 -/
noncomputable def top1 (k : Nat) (p : Co) : Co → Nat :=
  List.rec (motive := fun _ => Co → Nat) (fun _ => 0)
    (fun c _ r q => List.rec (Nat.add c (Nat.mul k (r []))) (fun d q' _ => Nat.add (Nat.sub c d) (Nat.mul k (r q'))) q) p
noncomputable def top2 (h k : Nat) (p : Co2) : Co2 → Nat :=
  List.rec (motive := fun _ => Co2 → Nat) (fun _ => 0)
    (fun c _ r q => List.rec (Nat.add (top1 k c []) (Nat.mul h (r []))) (fun d q' _ => Nat.add (top1 k c d) (Nat.mul h (r q'))) q) p

theorem ev_nonneg {y : Rat} (h : 0 ≤ y) : ∀ p : Co, 0 ≤ ev p y := by
  intro p
  induction p with
  | nil => exact Rat.le_refl
  | cons c p ih =>
    rw [ev_cons]
    have : (0 : Rat) ≤ c := by exact_mod_cast Nat.zero_le c
    have := Rat.mul_nonneg h ih; grind

theorem ev2_nonneg {x y : Rat} (hx : 0 ≤ x) (h : 0 ≤ y) : ∀ p : Co2, 0 ≤ ev2 p x y := by
  intro p
  induction p with
  | nil => exact Rat.le_refl
  | cons c p ih => rw [ev2_cons]; have := ev_nonneg h c; have := Rat.mul_nonneg hx ih; grind

theorem mul_top {x a : Rat} {h t : Nat} (h0 : 0 ≤ x) (h1 : x ≤ h) (ha : a ≤ t) : x * a ≤ ((h * t : Nat) : Rat) := by
  have t0 : (0 : Rat) ≤ t := by exact_mod_cast Nat.zero_le t
  have := Rat.mul_le_mul_of_nonneg_left ha h0
  have := Rat.mul_le_mul_of_nonneg_right h1 t0
  push_cast; grind

theorem sub_cast (c d : Nat) : (c : Rat) - d ≤ ((c - d : Nat) : Rat) := by
  rcases Nat.le_total d c with h | h
  · have : ((c - d : Nat) : Rat) + d = c := by exact_mod_cast Nat.sub_add_cancel h
    grind
  · have : (c : Rat) ≤ d := by exact_mod_cast h
    rw [Nat.sub_eq_zero_of_le h]
    have : ((0 : Nat) : Rat) = 0 := rfl
    grind

theorem le_top1 {k : Nat} {y : Rat} (h0 : 0 ≤ y) (h1 : y ≤ k) : ∀ p q : Co, ev p y - ev q y ≤ top1 k p q := by
  intro p
  induction p with
  | nil => intro q; have := ev_nonneg h0 q; show (0 : Rat) - ev q y ≤ ((0 : Nat) : Rat); rw [show ((0 : Nat) : Rat) = 0 from rfl]; grind
  | cons c p ih =>
    intro q
    cases q with
    | nil =>
      have := mul_top h0 h1 (ih [])
      show (c + y * ev p y) - 0 ≤ ((c + k * top1 k p [] : Nat) : Rat)
      rw [ev_nil] at this; push_cast at this ⊢; grind
    | cons d q =>
      have := mul_top h0 h1 (ih q)
      have := sub_cast c d
      show (c + y * ev p y) - (d + y * ev q y) ≤ ((c - d + k * top1 k p q : Nat) : Rat)
      rw [Rat.natCast_add]; grind

theorem le_top2 {h k : Nat} {x y : Rat} (x0 : 0 ≤ x) (x1 : x ≤ h) (h0 : 0 ≤ y) (h1 : y ≤ k) : ∀ p q : Co2, ev2 p x y - ev2 q x y ≤ top2 h k p q := by
  intro p
  induction p with
  | nil => intro q; have := ev2_nonneg x0 h0 q; show (0 : Rat) - ev2 q x y ≤ ((0 : Nat) : Rat); rw [show ((0 : Nat) : Rat) = 0 from rfl]; grind
  | cons c p ih =>
    intro q
    cases q with
    | nil =>
      have := mul_top x0 x1 (ih [])
      have := le_top1 h0 h1 c []
      show (ev c y + x * ev2 p x y) - 0 ≤ ((top1 k c [] + h * top2 h k p [] : Nat) : Rat)
      rw [Rat.natCast_add]; rw [ev2_nil] at *; rw [ev_nil] at *; grind
    | cons d q =>
      have := mul_top x0 x1 (ih q)
      have := le_top1 h0 h1 c d
      show (ev c y + x * ev2 p x y) - (ev d y + x * ev2 q x y) ≤ ((top1 k c d + h * top2 h k p q : Nat) : Rat)
      rw [Rat.natCast_add]; grind

/-! ## The search -/

/-- polynomials with their coefficients over and under 0 -/
abbrev Dif := Co2 × Co2
noncomputable def Dif.at (d : Dif) (x y : Rat) : Rat := ev2 d.1 x y - ev2 d.2 x y

/-- the sum of the absolute values -/
noncomputable def total (ds : List Dif) (x y : Rat) : Rat := List.rec 0 (fun d _ r => ab (d.at x y) + r) ds

noncomputable def tops (h k : Nat) (ds : List Dif) : Nat :=
  List.rec 0 (fun d _ r => Nat.add (Nat.max (top2 h k d.1 d.2) (top2 h k d.2 d.1)) r) ds

noncomputable def each (f : Co2 → Co2) (ds : List Dif) : List Dif := List.rec [] (fun d _ r => (f d.1, f d.2) :: r) ds

/-- is `q` never over `p`? Everything but the constant part of `p` is on the other side -/
noncomputable def leads (h k : Nat) (p q : Co2) : Bool :=
  List.rec (Nat.ble (top2 h k q []) 0) (fun c p' _ => List.rec (Nat.ble (top2 h k q ([] :: p')) 0) (fun d c' _ => Nat.ble (top2 h k q ((0 :: c') :: p')) d) c) p

noncomputable def Dif.add (a b : Dif) : Dif := (add2 a.1 b.1, add2 a.2 b.2)

/-- moves the ones that never change their sign from the list to `acc` -/
noncomputable def sift (h k : Nat) (go : Dif → List Dif → Bool) (ds : List Dif) : Dif → List Dif → Bool :=
  List.rec (motive := fun _ => Dif → List Dif → Bool) go
    (fun d _ r acc rest => cond (leads h k d.1 d.2) (r (acc.add d) rest) (cond (leads h k d.2 d.1) (r (acc.add (d.2, d.1)) rest) (r acc (d :: rest)))) ds

/-- is `acc` and the total of the others at most `m` for `x` from 0 to `2^h` and `y` from 0 to `2^k`? -/
noncomputable def under (m : Nat) (fuel : Nat) : Nat → Nat → Dif → List Dif → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Dif → List Dif → Bool) (fun h k acc ds => Nat.ble (Nat.add (top2 (Nat.pow 2 h) (Nat.pow 2 k) acc.1 acc.2) (tops (Nat.pow 2 h) (Nat.pow 2 k) ds)) m)
    (fun _ go h k acc ds => sift (Nat.pow 2 h) (Nat.pow 2 k) (fun acc ds =>
      cond (Nat.ble (Nat.add (top2 (Nat.pow 2 h) (Nat.pow 2 k) acc.1 acc.2) (tops (Nat.pow 2 h) (Nat.pow 2 k) ds)) m) true
      (cond (Nat.ble k h)
        (Nat.rec false (fun h' _ => and (go h' k acc ds) (go h' k (shiftX2 (Nat.pow 2 h') acc.1, shiftX2 (Nat.pow 2 h') acc.2) (each (shiftX2 (Nat.pow 2 h')) ds))) h)
        (Nat.rec false (fun k' _ => and (go h k' acc ds) (go h k' (shiftY2 (Nat.pow 2 k') acc.1, shiftY2 (Nat.pow 2 k') acc.2) (each (shiftY2 (Nat.pow 2 k')) ds))) k))) ds acc []) fuel

theorem total_nonneg (ds : List Dif) (x y : Rat) : 0 ≤ total ds x y := by
  induction ds with
  | nil => exact Rat.le_refl
  | cons d ds ih => have := ab_nonneg (d.at x y); show 0 ≤ ab (d.at x y) + total ds x y; grind

theorem le_tops {h k : Nat} {x y : Rat} (x0 : 0 ≤ x) (x1 : x ≤ h) (h0 : 0 ≤ y) (h1 : y ≤ k) : ∀ ds, total ds x y ≤ tops h k ds := by
  intro ds
  induction ds with
  | nil => exact Rat.le_refl
  | cons d ds ih =>
    show ab (d.at x y) + total ds x y ≤ ((max (top2 h k d.1 d.2) (top2 h k d.2 d.1) + tops h k ds : Nat) : Rat)
    have a := le_top2 x0 x1 h0 h1 d.1 d.2
    have b := le_top2 x0 x1 h0 h1 d.2 d.1
    have c : ((top2 h k d.1 d.2 : Nat) : Rat) ≤ (max (top2 h k d.1 d.2) (top2 h k d.2 d.1) : Nat) := by exact_mod_cast Nat.le_max_left _ _
    have e : ((top2 h k d.2 d.1 : Nat) : Rat) ≤ (max (top2 h k d.1 d.2) (top2 h k d.2 d.1) : Nat) := by exact_mod_cast Nat.le_max_right _ _
    have f : ab (d.at x y) ≤ (max (top2 h k d.1 d.2) (top2 h k d.2 d.1) : Nat) := by rw [ab_le]; unfold Dif.at; grind
    rw [Rat.natCast_add]; grind

theorem total_each {f : Co2 → Co2} {x y x' y' : Rat} (hf : ∀ p, ev2 (f p) x y = ev2 p x' y') : ∀ ds, total (each f ds) x y = total ds x' y' := by
  intro ds
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    show ab (ev2 (f d.1) x y - ev2 (f d.2) x y) + total (each f ds) x y = ab (ev2 d.1 x' y' - ev2 d.2 x' y') + total ds x' y'
    rw [hf, hf, ih]

theorem leads_spec {h k : Nat} {x y : Rat} (x0 : 0 ≤ x) (x1 : x ≤ h) (h0 : 0 ≤ y) (h1 : y ≤ k) {p q : Co2} (hl : leads h k p q = true) :
    0 ≤ Dif.at (p, q) x y := by
  have key : ∀ {q r : Co2} {n : Nat}, Nat.ble (top2 h k q r) n = true → ev2 q x y - ev2 r x y ≤ n := by
    intro q r n hb
    have a := le_top2 x0 x1 h0 h1 q r
    have b : ((top2 h k q r : Nat) : Rat) ≤ n := by exact_mod_cast Nat.le_of_ble_eq_true hb
    exact Rat.le_trans a b
  have z : ((0 : Nat) : Rat) = 0 := rfl
  show 0 ≤ ev2 p x y - ev2 q x y
  cases p with
  | nil => have := key hl; rw [z] at this; grind
  | cons c p =>
    cases c with
    | nil => have := key hl; rw [z] at this; grind
    | cons d c =>
      have := key (q := q) (r := (0 :: c) :: p) (n := d) hl
      rw [ev2_cons, ev_cons, z] at this
      rw [ev2_cons, ev_cons]; grind

theorem Dif.at_add (a b : Dif) (x y : Rat) : (a.add b).at x y = a.at x y + b.at x y := by
  show ev2 (add2 a.1 b.1) x y - ev2 (add2 a.2 b.2) x y = (ev2 a.1 x y - ev2 a.2 x y) + (ev2 b.1 x y - ev2 b.2 x y)
  rw [ev2_add2, ev2_add2]; grind

theorem sift_spec {h k : Nat} {x y : Rat} (x0 : 0 ≤ x) (x1 : x ≤ h) (h0 : 0 ≤ y) (h1 : y ≤ k) {go : Dif → List Dif → Bool} :
    ∀ (ds : List Dif) (acc : Dif) (rest : List Dif), sift h k go ds acc rest = true →
      ∃ acc' rest', go acc' rest' = true ∧ acc'.at x y + total rest' x y = acc.at x y + total rest x y + total ds x y := by
  intro ds
  induction ds with
  | nil => intro acc rest hs; exact ⟨acc, rest, hs, by show _ = acc.at x y + total rest x y + 0; grind⟩
  | cons d ds ih =>
    intro acc rest hs
    have t : total (d :: ds) x y = ab (d.at x y) + total ds x y := rfl
    have hs : cond (leads h k d.1 d.2) (sift h k go ds (acc.add d) rest) (cond (leads h k d.2 d.1) (sift h k go ds (acc.add (d.2, d.1)) rest) (sift h k go ds acc (d :: rest))) = true := hs
    cases h2 : leads h k d.1 d.2 with
    | true =>
      rw [h2] at hs
      obtain ⟨a, r, h3, h4⟩ := ih _ _ hs
      have h5 := leads_spec x0 x1 h0 h1 h2
      exact ⟨a, r, h3, by rw [h4, Dif.at_add, t, ab_of_nonneg h5]; grind⟩
    | false =>
      rw [h2] at hs
      cases h6 : leads h k d.2 d.1 with
      | true =>
        rw [h6] at hs
        obtain ⟨a, r, h3, h4⟩ := ih _ _ hs
        have h5 := leads_spec x0 x1 h0 h1 h6
        have h7 : Dif.at (d.2, d.1) x y = -d.at x y := by show ev2 d.2 x y - ev2 d.1 x y = -(ev2 d.1 x y - ev2 d.2 x y); grind
        exact ⟨a, r, h3, by rw [h4, Dif.at_add, t, h7, ab_of_nonpos (by grind)]; grind⟩
      | false =>
        rw [h6] at hs
        obtain ⟨a, r, h3, h4⟩ := ih _ _ hs
        exact ⟨a, r, h3, by rw [h4, t]; show _ + (ab (d.at x y) + total rest x y) + _ = _; grind⟩

/-- **`under` is right** -/
theorem total_le {m : Nat} : ∀ {fuel h k : Nat} {acc : Dif} {ds : List Dif}, under m fuel h k acc ds = true →
    ∀ {x y : Rat}, 0 ≤ x → x ≤ (2 ^ h : Nat) → 0 ≤ y → y ≤ (2 ^ k : Nat) → acc.at x y + total ds x y ≤ m := by
  have base : ∀ {h k : Nat} {acc : Dif} {ds : List Dif}, Nat.ble (Nat.add (top2 (Nat.pow 2 h) (Nat.pow 2 k) acc.1 acc.2) (tops (Nat.pow 2 h) (Nat.pow 2 k) ds)) m = true →
      ∀ {x y : Rat}, 0 ≤ x → x ≤ (2 ^ h : Nat) → 0 ≤ y → y ≤ (2 ^ k : Nat) → acc.at x y + total ds x y ≤ m := by
    intro h k acc ds hb x y x0 x1 y0 y1
    have h1 := le_tops x0 x1 y0 y1 ds
    have h2 := le_top2 x0 x1 y0 y1 acc.1 acc.2
    have h3 : ((top2 (2 ^ h) (2 ^ k) acc.1 acc.2 + tops (2 ^ h) (2 ^ k) ds : Nat) : Rat) ≤ m := by exact_mod_cast Nat.le_of_ble_eq_true hb
    rw [Rat.natCast_add] at h3
    unfold Dif.at; grind
  have half : ∀ n : Nat, ((2 ^ (n + 1) : Nat) : Rat) = (2 ^ n : Nat) + (2 ^ n : Nat) := by
    intro n; rw [← Rat.natCast_add]; congr 1; omega
  intro fuel
  induction fuel with
  | zero => intro h k acc ds hu; exact base hu
  | succ fuel ih =>
    intro h k acc ds hu x y x0 x1 y0 y1
    obtain ⟨acc', ds', hu, he⟩ := sift_spec x0 x1 y0 y1 ds acc [] hu
    have e0 : total [] x y = 0 := rfl
    rw [e0, Rat.add_zero] at he
    rw [← he]
    clear he e0
    revert hu; generalize acc' = acc; generalize ds' = ds; intro hu
    change cond (Nat.ble (Nat.add (top2 (Nat.pow 2 h) (Nat.pow 2 k) acc.1 acc.2) (tops (Nat.pow 2 h) (Nat.pow 2 k) ds)) m) true
      (cond (Nat.ble k h)
        (Nat.rec false (fun h' _ => and (under m fuel h' k acc ds) (under m fuel h' k (shiftX2 (Nat.pow 2 h') acc.1, shiftX2 (Nat.pow 2 h') acc.2) (each (shiftX2 (Nat.pow 2 h')) ds))) h)
        (Nat.rec false (fun k' _ => and (under m fuel h k' acc ds) (under m fuel h k' (shiftY2 (Nat.pow 2 k') acc.1, shiftY2 (Nat.pow 2 k') acc.2) (each (shiftY2 (Nat.pow 2 k')) ds))) k)) = true at hu
    cases hb : Nat.ble (Nat.add (top2 (Nat.pow 2 h) (Nat.pow 2 k) acc.1 acc.2) (tops (Nat.pow 2 h) (Nat.pow 2 k) ds)) m with
    | true => exact base hb x0 x1 y0 y1
    | false =>
      rw [hb] at hu
      cases hk : Nat.ble k h with
      | true =>
        rw [hk] at hu
        cases h with
        | zero => exact absurd hu (by simp)
        | succ h =>
          have hu : under m fuel h k acc ds = true ∧ under m fuel h k (shiftX2 (2 ^ h) acc.1, shiftX2 (2 ^ h) acc.2) (each (shiftX2 (2 ^ h)) ds) = true := by simpa using hu
          rw [half] at x1
          rcases Rat.le_total (a := x) (b := ((2 ^ h : Nat) : Rat)) with hx | hx
          · exact ih hu.1 x0 hx y0 y1
          · have := ih hu.2 (x := x - (2 ^ h : Nat)) (y := y) (by grind) (by grind) y0 y1
            rw [total_each fun p => ev2_shiftX (2 ^ h) _ _ p] at this
            unfold Dif.at at this; rw [ev2_shiftX, ev2_shiftX] at this
            rwa [show ((2 ^ h : Nat) : Rat) + (x - (2 ^ h : Nat)) = x by grind] at this
      | false =>
        rw [hk] at hu
        cases k with
        | zero => exact absurd hu (by simp)
        | succ k =>
          have hu : under m fuel h k acc ds = true ∧ under m fuel h k (shiftY2 (2 ^ k) acc.1, shiftY2 (2 ^ k) acc.2) (each (shiftY2 (2 ^ k)) ds) = true := by simpa using hu
          rw [half] at y1
          rcases Rat.le_total (a := y) (b := ((2 ^ k : Nat) : Rat)) with hy | hy
          · exact ih hu.1 x0 x1 y0 hy
          · have := ih hu.2 (x := x) (y := y - (2 ^ k : Nat)) x0 x1 (by grind) (by grind)
            rw [total_each fun p => ev2_shiftY (2 ^ k) _ _ p] at this
            unfold Dif.at at this; rw [ev2_shiftY, ev2_shiftY] at this
            rwa [show ((2 ^ k : Nat) : Rat) + (y - (2 ^ k : Nat)) = y by grind] at this

/-! ## Polynomials as expressions

`num p n d` is `(p - n) / d`. -/

inductive Pe where
  | num (p n d : Nat)
  | x
  | y
  | add (a b : Pe)
  | sub (a b : Pe)
  | mul (a b : Pe)

namespace Pe

def val (x y : Rat) : Pe → Rat
  | num p n d => ((p : Rat) - n) / d
  | .x => x
  | .y => y
  | add a b => val x y a + val x y b
  | sub a b => val x y a - val x y b
  | mul a b => val x y a * val x y b

/-- the polynomials over and under 0, and the denominator, for `x / s` and `y / t` -/
structure Frac where
  p : Co2
  n : Co2
  d : Nat

noncomputable def Frac.add (a b : Frac) : Frac :=
  cond (Nat.beq a.d b.d) ⟨add2 a.p b.p, add2 a.n b.n, a.d⟩
    ⟨add2 (smul2 b.d a.p) (smul2 a.d b.p), add2 (smul2 b.d a.n) (smul2 a.d b.n), Nat.mul a.d b.d⟩
noncomputable def Frac.neg (a : Frac) : Frac := ⟨a.n, a.p, a.d⟩
noncomputable def Frac.mul (a b : Frac) : Frac :=
  ⟨add2 (mul2 a.p b.p) (mul2 a.n b.n), add2 (mul2 a.p b.n) (mul2 a.n b.p), Nat.mul a.d b.d⟩

noncomputable def frac (s t : Nat) (e : Pe) : Frac :=
  Pe.rec (fun p n d => ⟨[[p]], [[n]], d⟩) ⟨[[], [1]], [], s⟩ ⟨[[0, 1]], [], t⟩ (fun _ _ a b => a.add b) (fun _ _ a b => a.add b.neg) (fun _ _ a b => a.mul b) e

/-- no denominator is 0 -/
def ok : Pe → Bool
  | num _ _ d => d != 0
  | .x => true
  | .y => true
  | add a b => ok a && ok b
  | sub a b => ok a && ok b
  | mul a b => ok a && ok b

theorem frac_spec {s t : Nat} (hs : s ≠ 0) (ht : t ≠ 0) (x y : Rat) : ∀ e : Pe, e.ok = true →
    (e.frac s t).d ≠ 0 ∧ e.val (x / s) (y / t) * (e.frac s t).d = ev2 (e.frac s t).p x y - ev2 (e.frac s t).n x y := by
  have div : ∀ {n : Nat} (_ : n ≠ 0) (a : Rat), a / n * n = a := by
    intro n hn a
    rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ (by exact_mod_cast hn), Rat.mul_one]
  have hadd : ∀ (a b : Frac) (u v : Rat), a.d ≠ 0 → b.d ≠ 0 → u * a.d = ev2 a.p x y - ev2 a.n x y → v * b.d = ev2 b.p x y - ev2 b.n x y →
      (a.add b).d ≠ 0 ∧ (u + v) * (a.add b).d = ev2 (a.add b).p x y - ev2 (a.add b).n x y := by
    intro a b u v ha hb h1 h2
    unfold Frac.add
    cases h : Nat.beq a.d b.d with
    | true =>
      have h := Nat.eq_of_beq_eq_true h
      dsimp only [cond]
      rw [ev2_add2, ev2_add2]
      rw [← h] at h2
      exact ⟨ha, by grind⟩
    | false =>
      dsimp only [cond]
      rw [ev2_add2, ev2_add2, ev2_smul2, ev2_smul2, ev2_smul2, ev2_smul2]
      refine ⟨Nat.mul_ne_zero ha hb, ?_⟩
      rw [show ((Nat.mul a.d b.d : Nat) : Rat) = a.d * b.d from Rat.natCast_mul _ _]
      grind
  intro e
  induction e with
  | num p n d =>
    intro h
    have hd : d ≠ 0 := by simpa [ok] using h
    refine ⟨hd, ?_⟩
    show ((p : Rat) - n) / d * d = ((p + y * 0) + x * 0) - ((n + y * 0) + x * 0)
    rw [div hd]; grind
  | x =>
    intro _
    refine ⟨hs, ?_⟩
    show x / s * s = (0 + x * (((1 : Nat) : Rat) + y * 0 + x * 0)) - 0
    rw [div hs, show ((1 : Nat) : Rat) = 1 from rfl]; grind
  | y =>
    intro _
    refine ⟨ht, ?_⟩
    show y / t * t = (((0 : Nat) : Rat) + y * (((1 : Nat) : Rat) + y * 0) + x * 0) - 0
    rw [div ht, show ((1 : Nat) : Rat) = 1 from rfl, show ((0 : Nat) : Rat) = 0 from rfl]; grind
  | add a b iha ihb =>
    intro h
    have h : a.ok = true ∧ b.ok = true := by simpa [ok] using h
    exact hadd _ _ _ _ (iha h.1).1 (ihb h.2).1 (iha h.1).2 (ihb h.2).2
  | sub a b iha ihb =>
    intro h
    have h : a.ok = true ∧ b.ok = true := by simpa [ok] using h
    have h2 := (ihb h.2).2
    have := hadd (a.frac s t) (b.frac s t).neg (a.val (x / s) (y / t)) (-b.val (x / s) (y / t)) (iha h.1).1 (ihb h.2).1 (iha h.1).2
      (by show -b.val (x / s) (y / t) * (b.frac s t).d = ev2 (b.frac s t).n x y - ev2 (b.frac s t).p x y; grind)
    rw [show (sub a b).val (x / s) (y / t) = a.val (x / s) (y / t) + -b.val (x / s) (y / t) by show a.val (x / s) (y / t) - b.val (x / s) (y / t) = _; grind]
    exact this
  | mul a b iha ihb =>
    intro h
    have h : a.ok = true ∧ b.ok = true := by simpa [ok] using h
    have h1 := (iha h.1).2
    have h2 := (ihb h.2).2
    refine ⟨Nat.mul_ne_zero (iha h.1).1 (ihb h.2).1, ?_⟩
    show a.val (x / s) (y / t) * b.val (x / s) (y / t) * ((Nat.mul (a.frac s t).d (b.frac s t).d : Nat) : Rat) =
      ev2 (add2 (mul2 (a.frac s t).p (b.frac s t).p) (mul2 (a.frac s t).n (b.frac s t).n)) x y -
      ev2 (add2 (mul2 (a.frac s t).p (b.frac s t).n) (mul2 (a.frac s t).n (b.frac s t).p)) x y
    rw [ev2_add2, ev2_add2, ev2_mul2, ev2_mul2, ev2_mul2, ev2_mul2, show ((Nat.mul (a.frac s t).d (b.frac s t).d : Nat) : Rat) = (a.frac s t).d * (b.frac s t).d from Rat.natCast_mul _ _]
    have : a.val (x / s) (y / t) * b.val (x / s) (y / t) * ((a.frac s t).d * (b.frac s t).d) =
      (a.val (x / s) (y / t) * (a.frac s t).d) * (b.val (x / s) (y / t) * (b.frac s t).d) := by grind
    rw [this, h1, h2]; grind

/-- the sum of the absolute values -/
def total (es : List Pe) (x y : Rat) : Rat := match es with
  | [] => 0
  | e :: es => ab (e.val x y) + total es x y

/-- a denominator for all -/
noncomputable def den (s t : Nat) (es : List Pe) : Nat := List.rec 1 (fun (e : Pe) _ r => Nat.lcm (e.frac s t).d r) es

/-- over the denominator `d` -/
noncomputable def Frac.over (d : Nat) (a : Frac) : Dif := cond (Nat.beq a.d d) (a.p, a.n) (smul2 (Nat.div d a.d) a.p, smul2 (Nat.div d a.d) a.n)

noncomputable def fits (s t d : Nat) (es : List Pe) : Bool :=
  List.rec true (fun (e : Pe) _ r => and (and e.ok (Nat.beq (Nat.mul (Nat.div d (e.frac s t).d) (e.frac s t).d) d)) r) es
noncomputable def difs (s t d : Nat) (es : List Pe) : List Dif := List.rec [] (fun (e : Pe) _ r => (e.frac s t).over d :: r) es

/-- is the total at most `p / q` for `x` from 0 to `2^h / s` and `y` from 0 to `2^k / t`? -/
noncomputable def small (s t p q fuel h k : Nat) (es : List Pe) : Bool :=
  and (and (Nat.ble 1 s) (and (Nat.ble 1 t) (and (Nat.ble 1 q) (Nat.ble 1 (den s t es))))) (and (fits s t (den s t es) es)
    (under (Nat.div (Nat.mul p (den s t es)) q) fuel h k ([], []) (difs s t (den s t es) es)))

theorem difs_spec {s t d : Nat} (hs : s ≠ 0) (ht : t ≠ 0) (x y : Rat) : ∀ es : List Pe, fits s t d es = true →
    total es (x / s) (y / t) * d = MeasureProof.total (difs s t d es) x y := by
  intro es
  induction es with
  | nil => intro _; show (0 : Rat) * d = 0; grind
  | cons e es ih =>
    intro hd
    have hd : (and (and e.ok (Nat.beq (Nat.mul (Nat.div d (e.frac s t).d) (e.frac s t).d) d)) (fits s t d es)) = true := hd
    rw [Bool.and_eq_true, Bool.and_eq_true] at hd
    have h3 := (frac_spec hs ht x y e hd.1.1).2
    have h4 : d / (e.frac s t).d * (e.frac s t).d = d := Nat.eq_of_beq_eq_true hd.1.2
    have d0 : (0 : Rat) ≤ d := by exact_mod_cast Nat.zero_le d
    have h5 : e.val (x / s) (y / t) * d = ((e.frac s t).over d).at x y := by
      unfold Frac.over
      cases h : Nat.beq (e.frac s t).d d with
      | true => rw [Nat.eq_of_beq_eq_true h] at h3; exact h3
      | false =>
        show _ = ev2 (smul2 (d / (e.frac s t).d) (e.frac s t).p) x y - ev2 (smul2 (d / (e.frac s t).d) (e.frac s t).n) x y
        rw [ev2_smul2, ev2_smul2]
        have h4' : ((d / (e.frac s t).d : Nat) : Rat) * (e.frac s t).d = d := by exact_mod_cast h4
        rw [← h4']; grind
    show (ab (e.val (x / s) (y / t)) + total es (x / s) (y / t)) * d = ab (((e.frac s t).over d).at x y) + MeasureProof.total (difs s t d es) x y
    rw [← ih hd.2, ← h5, ab_mul, ab_of_nonneg d0]; grind

theorem small_spec {s t p q fuel h k : Nat} {es : List Pe} (hu : small s t p q fuel h k es = true) {x y : Rat}
    (x0 : 0 ≤ x) (x1 : x * s ≤ (2 ^ h : Nat)) (y0 : 0 ≤ y) (y1 : y * t ≤ (2 ^ k : Nat)) : total es x y ≤ (p : Rat) / q := by
  unfold small at hu
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hu
  obtain ⟨⟨hs, ht, hq, hden⟩, hd, hu⟩ := hu
  have hs := Nat.le_of_ble_eq_true hs
  have ht := Nat.le_of_ble_eq_true ht
  have hq := Nat.le_of_ble_eq_true hq
  have hden := Nat.le_of_ble_eq_true hden
  have s0 : (0 : Rat) ≤ s := by exact_mod_cast Nat.zero_le s
  have t0 : (0 : Rat) ≤ t := by exact_mod_cast Nat.zero_le t
  have h1 := total_le hu (Rat.mul_nonneg x0 s0) x1 (Rat.mul_nonneg y0 t0) y1
  have div : ∀ {n : Nat} (_ : 1 ≤ n) (a : Rat), a * n / n = a := by
    intro n hn a
    rw [Rat.div_def, Rat.mul_assoc, Rat.mul_inv_cancel _ (by have : n ≠ 0 := by omega
                                                             exact_mod_cast this), Rat.mul_one]
  have e0 : Dif.at ([], []) (x * s) (y * t) = 0 := by show (0 : Rat) - 0 = 0; grind
  rw [e0, Rat.zero_add, ← difs_spec (by omega) (by omega) _ _ _ hd, div hs, div ht] at h1
  generalize den s t es = d at *
  have q0 : (0 : Rat) < q := by exact_mod_cast hq
  have d0 : (0 : Rat) < d := by exact_mod_cast hden
  have h3 : ((Nat.div (Nat.mul p d) q : Nat) : Rat) * q ≤ p * d := by exact_mod_cast Nat.div_mul_le_self (p * d) q
  have h4 := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt q0)
  have h5 : (total es x y * q) * d ≤ p * d := by grind
  have h6 : total es x y * q ≤ p := by
    have := Rat.mul_le_mul_of_nonneg_right h5 (Rat.le_of_lt (Rat.inv_pos.2 d0))
    rwa [Rat.mul_assoc, Rat.mul_inv_cancel _ (by grind), Rat.mul_one, Rat.mul_assoc, Rat.mul_inv_cancel _ (by grind), Rat.mul_one] at this
  have := Rat.mul_le_mul_of_nonneg_right h6 (Rat.le_of_lt (Rat.inv_pos.2 q0))
  rwa [Rat.mul_assoc, Rat.mul_inv_cancel _ (by grind), Rat.mul_one, ← Rat.div_def] at this

end Pe
end MeasureProof
