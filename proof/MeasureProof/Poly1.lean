import MeasureProof.Poly

/-! # The largest value of polynomials in an interval

The same as in Poly.lean for one variable, from 0 to a whole number. -/

namespace MeasureProof

abbrev Dif1 := Co × Co
noncomputable def Dif1.at (d : Dif1) (x : Rat) : Rat := ev d.1 x - ev d.2 x
noncomputable def Dif1.add (a b : Dif1) : Dif1 := (add1 a.1 b.1, add1 a.2 b.2)
noncomputable def Dif1.neg (a : Dif1) : Dif1 := (a.2, a.1)
noncomputable def Dif1.smul (k : Nat) (a : Dif1) : Dif1 := (smul1 k a.1, smul1 k a.2)
noncomputable def Dif1.mul (a b : Dif1) : Dif1 := (add1 (mul1 a.1 b.1) (mul1 a.2 b.2), add1 (mul1 a.1 b.2) (mul1 a.2 b.1))
/-- from `a` on -/
noncomputable def Dif1.shift (a : Nat) (d : Dif1) : Dif1 := (shiftY a d.1, shiftY a d.2)

theorem Dif1.at_add (a b : Dif1) (x : Rat) : (a.add b).at x = a.at x + b.at x := by
  show ev (add1 a.1 b.1) x - ev (add1 a.2 b.2) x = (ev a.1 x - ev a.2 x) + (ev b.1 x - ev b.2 x); rw [ev_add1, ev_add1]; grind
theorem Dif1.at_neg (a : Dif1) (x : Rat) : a.neg.at x = -a.at x := by show ev a.2 x - ev a.1 x = -(ev a.1 x - ev a.2 x); grind
theorem Dif1.at_smul (k : Nat) (a : Dif1) (x : Rat) : (a.smul k).at x = k * a.at x := by
  show ev (smul1 k a.1) x - ev (smul1 k a.2) x = k * (ev a.1 x - ev a.2 x); rw [ev_smul1, ev_smul1]; grind
theorem Dif1.at_mul (a b : Dif1) (x : Rat) : (a.mul b).at x = a.at x * b.at x := by
  show ev (add1 (mul1 a.1 b.1) (mul1 a.2 b.2)) x - ev (add1 (mul1 a.1 b.2) (mul1 a.2 b.1)) x = (ev a.1 x - ev a.2 x) * (ev b.1 x - ev b.2 x)
  rw [ev_add1, ev_add1, ev_mul1, ev_mul1, ev_mul1, ev_mul1]; grind
theorem Dif1.at_shift (k : Nat) (a : Dif1) (x : Rat) : (a.shift k).at x = a.at (k + x) := by
  show ev (shiftY k a.1) x - ev (shiftY k a.2) x = ev a.1 (k + x) - ev a.2 (k + x); rw [ev_shiftY, ev_shiftY]

noncomputable def total1 (ds : List Dif1) (x : Rat) : Rat := List.rec 0 (fun d _ r => ab (d.at x) + r) ds
theorem total1_cons (d : Dif1) (ds : List Dif1) (x : Rat) : total1 (d :: ds) x = ab (d.at x) + total1 ds x := rfl
theorem total1_nil (x : Rat) : total1 [] x = 0 := rfl

noncomputable def tops1 (k : Nat) (ds : List Dif1) : Nat := List.rec 0 (fun d _ r => Nat.add (Nat.max (top1 k d.1 d.2) (top1 k d.2 d.1)) r) ds
noncomputable def shifts1 (a : Nat) (ds : List Dif1) : List Dif1 := List.rec [] (fun d _ r => Dif1.shift a d :: r) ds
/-- is `q` never over `p`? -/
noncomputable def leads1 (k : Nat) (p q : Co) : Bool := List.rec (Nat.ble (top1 k q []) 0) (fun d p' _ => Nat.ble (top1 k q (0 :: p')) d) p

noncomputable def sift1 (k : Nat) (go : Dif1 → List Dif1 → Bool) (ds : List Dif1) : Dif1 → List Dif1 → Bool :=
  List.rec (motive := fun _ => Dif1 → List Dif1 → Bool) go
    (fun d _ r acc rest => cond (leads1 k d.1 d.2) (r (acc.add d) rest) (cond (leads1 k d.2 d.1) (r (acc.add d.neg) rest) (r acc (d :: rest)))) ds

/-- is `acc` and the total of the others at most `m` from 0 to `k`? -/
noncomputable def under1 (m : Nat) (fuel : Nat) : Nat → Dif1 → List Dif1 → Bool :=
  Nat.rec (motive := fun _ => Nat → Dif1 → List Dif1 → Bool) (fun _ _ _ => false)
    (fun _ go k acc ds => sift1 k (fun acc ds => cond (Nat.ble (Nat.add (top1 k acc.1 acc.2) (tops1 k ds)) m) true
      (and (go (Nat.div k 2) acc ds) (go (Nat.sub k (Nat.div k 2)) (acc.shift (Nat.div k 2)) (shifts1 (Nat.div k 2) ds)))) ds acc []) fuel

theorem le_tops1 {k : Nat} {x : Rat} (h0 : 0 ≤ x) (h1 : x ≤ k) : ∀ ds, total1 ds x ≤ tops1 k ds := by
  intro ds
  induction ds with
  | nil => exact Rat.le_refl
  | cons d ds ih =>
    show ab (d.at x) + total1 ds x ≤ ((max (top1 k d.1 d.2) (top1 k d.2 d.1) + tops1 k ds : Nat) : Rat)
    have a := le_top1 h0 h1 d.1 d.2
    have b := le_top1 h0 h1 d.2 d.1
    have c : ((top1 k d.1 d.2 : Nat) : Rat) ≤ (max (top1 k d.1 d.2) (top1 k d.2 d.1) : Nat) := by exact_mod_cast Nat.le_max_left _ _
    have e : ((top1 k d.2 d.1 : Nat) : Rat) ≤ (max (top1 k d.1 d.2) (top1 k d.2 d.1) : Nat) := by exact_mod_cast Nat.le_max_right _ _
    have f : ab (d.at x) ≤ (max (top1 k d.1 d.2) (top1 k d.2 d.1) : Nat) := by rw [ab_le]; unfold Dif1.at; grind
    rw [Rat.natCast_add]; grind

theorem total_shifts1 (a : Nat) (x : Rat) : ∀ ds, total1 (shifts1 a ds) x = total1 ds (a + x) := by
  intro ds
  induction ds with
  | nil => rfl
  | cons d ds ih => show ab ((d.shift a).at x) + total1 (shifts1 a ds) x = ab (d.at (a + x)) + total1 ds (a + x); rw [ih, Dif1.at_shift]

theorem leads1_spec {k : Nat} {x : Rat} (h0 : 0 ≤ x) (h1 : x ≤ k) {p q : Co} (hl : leads1 k p q = true) : 0 ≤ Dif1.at (p, q) x := by
  have key : ∀ {r : Co} {n : Nat}, Nat.ble (top1 k q r) n = true → ev q x - ev r x ≤ n := by
    intro r n hb
    have b : ((top1 k q r : Nat) : Rat) ≤ n := by exact_mod_cast Nat.le_of_ble_eq_true hb
    exact Rat.le_trans (le_top1 h0 h1 q r) b
  have z : ((0 : Nat) : Rat) = 0 := rfl
  show 0 ≤ ev p x - ev q x
  cases p with
  | nil => have := key hl; rw [z] at this; grind
  | cons d p => have := key (r := 0 :: p) (n := d) hl; rw [ev_cons, z] at this; rw [ev_cons]; grind

theorem sift1_spec {k : Nat} {x : Rat} (h0 : 0 ≤ x) (h1 : x ≤ k) {go : Dif1 → List Dif1 → Bool} :
    ∀ (ds : List Dif1) (acc : Dif1) (rest : List Dif1), sift1 k go ds acc rest = true →
      ∃ acc' rest', go acc' rest' = true ∧ acc'.at x + total1 rest' x = acc.at x + total1 rest x + total1 ds x := by
  intro ds
  induction ds with
  | nil => intro acc rest hs; exact ⟨acc, rest, hs, by rw [total1_nil]; grind⟩
  | cons d ds ih =>
    intro acc rest hs
    have hs : cond (leads1 k d.1 d.2) (sift1 k go ds (acc.add d) rest) (cond (leads1 k d.2 d.1) (sift1 k go ds (acc.add d.neg) rest) (sift1 k go ds acc (d :: rest))) = true := hs
    cases h2 : leads1 k d.1 d.2 with
    | true =>
      rw [h2] at hs
      obtain ⟨a, r, h3, h4⟩ := ih _ _ hs
      have h5 : 0 ≤ d.at x := leads1_spec h0 h1 h2
      exact ⟨a, r, h3, by rw [h4, Dif1.at_add, total1_cons, ab_of_nonneg h5]; grind⟩
    | false =>
      rw [h2] at hs
      cases h6 : leads1 k d.2 d.1 with
      | true =>
        rw [h6] at hs
        obtain ⟨a, r, h3, h4⟩ := ih _ _ hs
        have h5 : 0 ≤ d.neg.at x := leads1_spec h0 h1 h6
        rw [Dif1.at_neg] at h5
        exact ⟨a, r, h3, by rw [h4, Dif1.at_add, Dif1.at_neg, total1_cons, ab_of_nonpos (by grind)]; grind⟩
      | false =>
        rw [h6] at hs
        obtain ⟨a, r, h3, h4⟩ := ih _ _ hs
        exact ⟨a, r, h3, by rw [h4, total1_cons, total1_cons]; grind⟩

/-- **`under1` is right** -/
theorem total1_le {m : Nat} : ∀ {fuel k : Nat} {acc : Dif1} {ds : List Dif1}, under1 m fuel k acc ds = true →
    ∀ {x : Rat}, 0 ≤ x → x ≤ k → acc.at x + total1 ds x ≤ m := by
  intro fuel
  induction fuel with
  | zero => intro k acc ds hu; exact absurd hu (by intro h; cases h)
  | succ fuel ih =>
    intro k acc ds hu x x0 x1
    obtain ⟨acc', ds', hu, he⟩ := sift1_spec x0 x1 ds acc [] hu
    rw [total1_nil, Rat.add_zero] at he
    rw [← he]
    clear he
    revert hu; generalize acc' = acc; generalize ds' = ds; intro hu
    cases hb : Nat.ble (Nat.add (top1 k acc.1 acc.2) (tops1 k ds)) m with
    | true =>
      have h1 := le_tops1 x0 x1 ds
      have h2 := le_top1 x0 x1 acc.1 acc.2
      have h3 : ((top1 k acc.1 acc.2 + tops1 k ds : Nat) : Rat) ≤ m := by exact_mod_cast Nat.le_of_ble_eq_true hb
      rw [Rat.natCast_add] at h3
      unfold Dif1.at; grind
    | false =>
      rw [hb] at hu
      have hu : (and (under1 m fuel (k / 2) acc ds) (under1 m fuel (k - k / 2) (acc.shift (k / 2)) (shifts1 (k / 2) ds))) = true := hu
      rw [Bool.and_eq_true] at hu
      rcases Rat.le_total (a := x) (b := ((k / 2 : Nat) : Rat)) with hx | hx
      · exact ih hu.1 x0 hx
      · have e : ((k - k / 2 : Nat) : Rat) + (k / 2 : Nat) = k := by exact_mod_cast Nat.sub_add_cancel (Nat.div_le_self k 2)
        have := ih hu.2 (x := x - (k / 2 : Nat)) (by grind) (by grind)
        rwa [total_shifts1, Dif1.at_shift, show ((k / 2 : Nat) : Rat) + (x - (k / 2 : Nat)) = x by grind] at this

end MeasureProof
