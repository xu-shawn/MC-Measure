import MeasureProof.Interp
import MeasureProof.Poly1

/-! # Finding the largest error of the polynomials

`binOk` finds out whether `fault` is at most some number, for the middle node in a part of a lattice cell. It does that for some places of the
middle node (`lineOk`), and `gap_between` says what can be in between. For one place of the middle node, the error is one polynomial between each
two lattice lines.

Everything is in whole numbers here. A lattice cell has the length `Q`, the nodes are `S` apart and the one in the middle is at `C`, from lattice
line -1. `V` is a place, `y` is how far it is from the first node. The errors are multiplied by `24 S^4 Q^6`.

If no lattice line is near the nodes, the error is known exactly (`gap_smooth`). -/

namespace MeasureProof

/-! ## The errors in between are all the same polynomial -/

def omega (x : Rat) : Rat := x * (x * x - 1) * (x * x - 4)

theorem bent_eq (s x : Rat) : bent s x = s * (2 / 3 * ab (omega x)) := by
  have h : ∀ k < 5, ab (lag k x * (x - ((k : Rat) - 2))) = ab (omega x) * (match k with | 0 => 1 / 24 | 1 => 1 / 6 | 2 => 1 / 4 | 3 => 1 / 6 | _ => 1 / 24) := by
    intro k hk
    have c0 : ((0 : Nat) : Rat) = 0 := rfl; have c1 : ((1 : Nat) : Rat) = 1 := rfl; have c2 : ((2 : Nat) : Rat) = 2 := rfl
    have c3 : ((3 : Nat) : Rat) = 3 := rfl; have c4 : ((4 : Nat) : Rat) = 4 := rfl
    have two : ∀ c : Rat, 0 ≤ c → ∀ e, (e = omega x * c ∨ e = -(omega x * c)) → ab e = ab (omega x) * c := by
      intro c hc e he
      rcases he with he | he <;> rw [he] <;> (try rw [ab_neg]) <;> rw [ab_mul, ab_of_nonneg hc]
    match k with
    | 0 => refine two _ (by grind) _ (Or.inl ?_); rw [c0]; unfold lag omega; grind
    | 1 => refine two _ (by grind) _ (Or.inr ?_); rw [c1]; unfold lag omega; grind
    | 2 => refine two _ (by grind) _ (Or.inl ?_); rw [c2]; unfold lag omega; grind
    | 3 => refine two _ (by grind) _ (Or.inr ?_); rw [c3]; unfold lag omega; grind
    | 4 => refine two _ (by grind) _ (Or.inl ?_); rw [c4]; unfold lag omega; grind
    | k + 5 => omega
  unfold bent
  rw [sum_congr h, sum5]; grind

/-! ## In whole numbers -/

/-- `Q^5 fade (t / Q)` -/
noncomputable def fadeN (Q t : Nat) : Nat := Nat.mul (Nat.mul (Nat.mul t t) t) (Nat.sub (Nat.add (Nat.mul 6 (Nat.mul t t)) (Nat.mul 10 (Nat.mul Q Q))) (Nat.mul 15 (Nat.mul t Q)))

theorem fadeN_eq {Q t : Nat} {r : Rat} (h : (t : Rat) = Q * r) : (fadeN Q t : Rat) = (Q : Rat) * Q * Q * Q * Q * fade r := by
  have le : 15 * (t * Q) ≤ 6 * (t * t) + 10 * (Q * Q) := by
    have : ((15 * (t * Q) : Nat) : Rat) ≤ ((6 * (t * t) + 10 * (Q * Q) : Nat) : Rat) := by
      push_cast; have := sq_nonneg (4 * (t : Rat) - 5 * Q); have := sq_nonneg (t : Rat); have := sq_nonneg (Q : Rat); grind
    exact_mod_cast this
  have e : ((6 * (t * t) + 10 * (Q * Q) - 15 * (t * Q) : Nat) : Rat) = 6 * (t * t) + 10 * (Q * Q) - 15 * (t * Q) := by
    have : ((6 * (t * t) + 10 * (Q * Q) - 15 * (t * Q) : Nat) : Rat) + (15 * (t * Q) : Nat) = (6 * (t * t) + 10 * (Q * Q) : Nat) := by exact_mod_cast Nat.sub_add_cancel le
    push_cast at this; grind
  show ((t * t * t * (6 * (t * t) + 10 * (Q * Q) - 15 * (t * Q)) : Nat) : Rat) = _
  rw [Rat.natCast_mul, e]; push_cast; rw [h]; unfold fade; grind

/-- `Q^5` times the weight of lattice line `l` at `V` -/
noncomputable def nodeW (Q l V : Nat) : Nat :=
  cond (Nat.ble (Nat.add V Q) (Nat.mul l Q)) 0 (cond (Nat.ble V (Nat.mul l Q)) (fadeN Q (Nat.sub (Nat.add V Q) (Nat.mul l Q)))
    (cond (Nat.ble V (Nat.add (Nat.mul l Q) Q)) (fadeN Q (Nat.sub (Nat.add (Nat.mul l Q) Q) V)) 0))

theorem nodeW_eq {Q l V : Nat} {v : Rat} (hQ : 0 < Q) (h : (V : Rat) = Q * v) : (nodeW Q l V : Rat) = (Q : Rat) * Q * Q * Q * Q * wt (v - l) := by
  have q0 : (0 : Rat) < Q := by exact_mod_cast hQ
  have z : ((0 : Nat) : Rat) = 0 := rfl
  have le : ∀ {a b : Rat}, (Q : Rat) * a ≤ Q * b → a ≤ b := le_of_mul_le q0
  have sub : ∀ {a b : Nat}, b ≤ a → ((a - b : Nat) : Rat) = a - b := by
    intro a b h
    have : ((a - b : Nat) : Rat) + b = a := by exact_mod_cast Nat.sub_add_cancel h
    grind
  unfold nodeW
  cases h1 : Nat.ble (Nat.add V Q) (Nat.mul l Q) with
  | true =>
    have h1 : ((V + Q : Nat) : Rat) ≤ (l * Q : Nat) := by exact_mod_cast Nat.le_of_ble_eq_true h1
    push_cast at h1
    have : v + 1 ≤ l := le (by grind)
    show ((0 : Nat) : Rat) = _; rw [(wt_low (by grind)).1, z]; grind
  | false =>
    have h1' : ¬ V + Q ≤ l * Q := fun h => by rw [show Nat.ble (Nat.add V Q) (Nat.mul l Q) = true from Nat.ble_eq_true_of_le h] at h1; cases h1
    have h1 : ((l * Q : Nat) : Rat) ≤ (V + Q : Nat) := by exact_mod_cast (by omega : l * Q ≤ V + Q)
    push_cast at h1
    have a1 : (l : Rat) ≤ v + 1 := le (by grind)
    dsimp only [cond]
    cases h2 : Nat.ble V (Nat.mul l Q) with
    | true =>
      have h2 : ((V : Nat) : Rat) ≤ (l * Q : Nat) := by exact_mod_cast Nat.le_of_ble_eq_true h2
      push_cast at h2
      have a2 : v ≤ l := le (by grind)
      dsimp only [cond]
      rw [(wt_before (by grind) (by grind)).1]
      refine fadeN_eq ?_
      show ((V + Q - l * Q : Nat) : Rat) = _
      rw [sub (by omega)]; push_cast; grind
    | false =>
      have h2' : ¬ V ≤ l * Q := fun h => by rw [show Nat.ble V (Nat.mul l Q) = true from Nat.ble_eq_true_of_le h] at h2; cases h2
      have h2 : ((l * Q : Nat) : Rat) ≤ (V : Nat) := by exact_mod_cast (by omega : l * Q ≤ V)
      push_cast at h2
      have a2 : l ≤ v := le (by grind)
      dsimp only [cond]
      cases h3 : Nat.ble V (Nat.add (Nat.mul l Q) Q) with
      | true =>
        have h3' : V ≤ l * Q + Q := Nat.le_of_ble_eq_true h3
        have h3 : ((V : Nat) : Rat) ≤ (l * Q + Q : Nat) := by exact_mod_cast h3'
        push_cast at h3
        have a3 : v ≤ l + 1 := le (by grind)
        dsimp only [cond]
        rw [(wt_after (by grind) (by grind)).1]
        refine fadeN_eq ?_
        show ((l * Q + Q - V : Nat) : Rat) = _
        rw [sub h3']; push_cast; grind
      | false =>
        have h3' : ¬ V ≤ l * Q + Q := fun h => by rw [show Nat.ble V (Nat.add (Nat.mul l Q) Q) = true from Nat.ble_eq_true_of_le h] at h3; cases h3
        have h3 : ((l * Q + Q : Nat) : Rat) ≤ (V : Nat) := by exact_mod_cast (by omega : l * Q + Q ≤ V)
        push_cast at h3
        have a3 : (l : Rat) + 1 ≤ v := le (by grind)
        dsimp only [cond]
        rw [(wt_high (by grind)).1, z]; grind

/-- `24 S^4` times the polynomial through 5 nodes, in `y` -/
noncomputable def comb (S g0 g1 g2 g3 g4 : Nat) : Dif1 :=
  ([Nat.mul (Nat.mul 24 g0) (Nat.mul (Nat.mul S S) (Nat.mul S S)), Nat.mul (Nat.add (Nat.mul 96 g1) (Nat.mul 32 g3)) (Nat.mul (Nat.mul S S) S),
    Nat.mul (Nat.add (Nat.mul 35 g0) (Nat.add (Nat.mul 114 g2) (Nat.mul 11 g4))) (Nat.mul S S), Nat.mul (Nat.add (Nat.mul 36 g1) (Nat.mul 28 g3)) S,
    Nat.add g0 (Nat.add (Nat.mul 6 g2) g4)],
   [0, Nat.mul (Nat.add (Nat.mul 50 g0) (Nat.add (Nat.mul 72 g2) (Nat.mul 6 g4))) (Nat.mul (Nat.mul S S) S), Nat.mul (Nat.add (Nat.mul 104 g1) (Nat.mul 56 g3)) (Nat.mul S S),
    Nat.mul (Nat.add (Nat.mul 10 g0) (Nat.add (Nat.mul 48 g2) (Nat.mul 6 g4))) S, Nat.add (Nat.mul 4 g1) (Nat.mul 4 g3)])

theorem comb_at (S g0 g1 g2 g3 g4 : Nat) (x : Rat) : (comb S g0 g1 g2 g3 g4).at (S * (x + 2)) =
    24 * ((S : Rat) * S * S * S) * (g0 * lag 0 x + g1 * lag 1 x + g2 * lag 2 x + g3 * lag 3 x + g4 * lag 4 x) := by
  unfold comb Dif1.at
  simp only [ev_cons, ev_nil, Nat.mul_eq, Nat.add_eq]
  push_cast
  unfold lag; grind

/-- `S^5 ω` -/
noncomputable def omegaN (S : Nat) : Dif1 := ([0, Nat.mul 24 (Nat.mul (Nat.mul S S) (Nat.mul S S)), 0, Nat.mul 35 (Nat.mul S S), 0, 1], [0, 0, Nat.mul 50 (Nat.mul (Nat.mul S S) S), 0, Nat.mul 10 S])
theorem omegaN_at (S : Nat) (x : Rat) : (omegaN S).at (S * (x + 2)) = (S : Rat) * S * S * S * S * MeasureProof.omega x := by
  unfold omegaN Dif1.at
  simp only [ev_cons, ev_nil, Nat.mul_eq]
  push_cast
  unfold MeasureProof.omega; grind

/-- `Q^5 fade ((r + x) / Q)` in `x` -/
noncomputable def fadeD (Q r : Nat) : Dif1 := Dif1.shift r ([0, 0, 0, Nat.mul 10 (Nat.mul Q Q), 0, 6], [0, 0, 0, 0, Nat.mul 15 Q])
theorem fadeD_at {Q r : Nat} {x t : Rat} (h : r + x = Q * t) : (fadeD Q r).at x = (Q : Rat) * Q * Q * Q * Q * fade t := by
  unfold fadeD; rw [Dif1.at_shift, h]
  unfold Dif1.at
  simp only [ev_cons, ev_nil, Nat.mul_eq]
  push_cast
  unfold fade; grind

/-- `Q^5` times the weight and `Q^6` times the weight with the distance, for line `l` between the lines `j` and `j + 1`, from `r` after line `j` on -/
noncomputable def edge (Q r j l : Nat) : Dif1 × Dif1 :=
  cond (Nat.beq l j) (Dif1.add ([Nat.mul (Nat.mul (Nat.mul Q Q) (Nat.mul Q Q)) Q], []) (fadeD Q r).neg,
      Dif1.mul ([r, 1], []) (Dif1.add ([Nat.mul (Nat.mul (Nat.mul Q Q) (Nat.mul Q Q)) Q], []) (fadeD Q r).neg))
    (cond (Nat.beq l (Nat.succ j)) (fadeD Q r, Dif1.mul ([r, 1], [Q]) (fadeD Q r)) (([], []), ([], [])))

theorem side_at {Q r j l : Nat} {x v : Rat} (h : r + x = Q * (v - j)) (h0 : (j : Rat) ≤ v) (h1 : v ≤ j + 1) :
    (edge Q r j l).1.at x = (Q : Rat) * Q * Q * Q * Q * wt (v - l) ∧ (edge Q r j l).2.at x = (Q : Rat) * Q * Q * Q * Q * Q * xt (v - l) := by
  have near := line_near h0 h1
  have fd := fadeD_at h
  have c1 : ((1 : Nat) : Rat) = 1 := rfl
  have e0 : Dif1.at ([], []) x = 0 := by show (0 : Rat) - 0 = 0; grind
  unfold edge
  cases hl : Nat.beq l j with
  | true =>
    have hl := Nat.eq_of_beq_eq_true hl
    subst hl
    have e5 : Dif1.at ([Nat.mul (Nat.mul (Nat.mul Q Q) (Nat.mul Q Q)) Q], []) x = (Q : Rat) * Q * Q * Q * Q := by
      unfold Dif1.at; simp only [ev_cons, ev_nil, Nat.mul_eq]; push_cast; grind
    have er : Dif1.at ([r, 1], []) x = r + x := by unfold Dif1.at; simp only [ev_cons, ev_nil, c1]; grind
    dsimp only [cond]
    rw [Dif1.at_mul, Dif1.at_add, Dif1.at_neg, fd, e5, er, h]
    unfold xt; rw [near.1]
    constructor <;> grind
  | false =>
    have hl : l ≠ j := fun h => by subst h; rw [show Nat.beq l l = true from Nat.beq_refl l] at hl; cases hl
    dsimp only [cond]
    cases hk : Nat.beq l (Nat.succ j) with
    | true =>
      have hk : l = j + 1 := Nat.eq_of_beq_eq_true hk
      subst hk
      have er : Dif1.at ([r, 1], [Q]) x = r + x - Q := by unfold Dif1.at; simp only [ev_cons, ev_nil, c1]; grind
      have ej : ((j + 1 : Nat) : Rat) = j + 1 := by push_cast; rfl
      dsimp only [cond]
      rw [Dif1.at_mul, fd, er, h]
      unfold xt; rw [near.2.2.2.1, ej]
      constructor <;> grind
    | false =>
      have hk : l ≠ j + 1 := fun h => by subst h; rw [show Nat.beq (j + 1) (Nat.succ j) = true from Nat.beq_refl (j + 1)] at hk; cases hk
      dsimp only [cond]
      have far := line_far h0 h1 hl hk
      rw [e0, far.1, far.2.2.2.1]; constructor <;> grind

/-- the errors for the weights of line `l`, from `V` on: `24 S^4 Q^6` times those. `A` is the first node -/
noncomputable def missW (Q S A V j l : Nat) : Dif1 :=
  Dif1.add ((edge Q (Nat.sub V (Nat.mul j Q)) j l).1.smul (Nat.mul (Nat.mul 24 (Nat.mul (Nat.mul S S) (Nat.mul S S))) Q))
    (Dif1.neg (Dif1.shift (Nat.sub V A) (Dif1.smul Q (comb S (nodeW Q l A) (nodeW Q l (Nat.add A S)) (nodeW Q l (Nat.add A (Nat.mul 2 S)))
      (nodeW Q l (Nat.add A (Nat.mul 3 S))) (nodeW Q l (Nat.add A (Nat.mul 4 S)))))))
/-- before or after the line -/
noncomputable def afterN (Q l V : Nat) : Nat := Nat.mul (Nat.sub V (Nat.mul l Q)) (nodeW Q l V)
noncomputable def beforeN (Q l V : Nat) : Nat := Nat.mul (Nat.sub (Nat.mul l Q) V) (nodeW Q l V)
noncomputable def missX (Q S A V j l : Nat) : Dif1 :=
  Dif1.add ((edge Q (Nat.sub V (Nat.mul j Q)) j l).2.smul (Nat.mul 24 (Nat.mul (Nat.mul S S) (Nat.mul S S))))
    (Dif1.neg (Dif1.shift (Nat.sub V A) (Dif1.add
      (comb S (afterN Q l A) (afterN Q l (Nat.add A S)) (afterN Q l (Nat.add A (Nat.mul 2 S))) (afterN Q l (Nat.add A (Nat.mul 3 S))) (afterN Q l (Nat.add A (Nat.mul 4 S))))
      (Dif1.neg (comb S (beforeN Q l A) (beforeN Q l (Nat.add A S)) (beforeN Q l (Nat.add A (Nat.mul 2 S))) (beforeN Q l (Nat.add A (Nat.mul 3 S)))
        (beforeN Q l (Nat.add A (Nat.mul 4 S))))))))

noncomputable def errors (Q S H A V j : Nat) : List Dif1 :=
  [missW Q S A V j 0, missX Q S A V j 0, missW Q S A V j 1, missX Q S A V j 1, missW Q S A V j 2, missX Q S A V j 2, missW Q S A V j 3, missX Q S A V j 3,
   Dif1.shift (Nat.sub V A) (Dif1.smul (Nat.mul 488 (Nat.mul (Nat.mul (Nat.mul Q Q) Q) (Nat.mul H H))) (omegaN S))]

section
variable {Q S H A V j : Nat} {t s x y : Rat} (hQ : 0 < Q) (hs : (S : Rat) = Q * s) (hA : (A : Rat) = Q * (t - 2 * s + 1)) (hV : A ≤ V) (hj : j * Q ≤ V)
  (hy : (V : Rat) + y = Q * (t + s * x + 1)) (h0 : (j : Rat) ≤ t + s * x + 1) (h1 : t + s * x + 1 ≤ j + 1)
include hQ hs hA hV hj hy h0 h1

omit hQ hV h0 h1 in
theorem from_line : ((V - j * Q : Nat) : Rat) + y = Q * (t + s * x + 1 - j) := by
  have : ((V - j * Q : Nat) : Rat) + (j * Q : Nat) = V := by exact_mod_cast Nat.sub_add_cancel hj
  push_cast at this; grind

omit hQ hj h0 h1 in
theorem from_first : ((V - A : Nat) : Rat) + y = S * (x + 2) := by
  have : ((V - A : Nat) : Rat) + A = V := by exact_mod_cast Nat.sub_add_cancel hV
  rw [hs]; grind

omit hV hj hy h0 h1 in
theorem node_at (l k : Nat) : (nodeW Q l (A + k * S) : Rat) = (Q : Rat) * Q * Q * Q * Q * wt (t + s * ((k : Rat) - 2) + 1 - l) :=
  nodeW_eq hQ (by push_cast; rw [hA, hs]; grind)

omit hV hj hy h0 h1 in
theorem node_at_x (l k : Nat) : (afterN Q l (A + k * S) : Rat) - beforeN Q l (A + k * S) = (Q : Rat) * Q * Q * Q * Q * Q * xt (t + s * ((k : Rat) - 2) + 1 - l) := by
  have n := node_at hQ hs hA l k
  have d : ∀ a b : Nat, ((a - b : Nat) : Rat) - (b - a : Nat) = a - b := by
    intro a b
    have z : ((0 : Nat) : Rat) = 0 := rfl
    rcases Nat.le_total a b with h | h
    · have : ((b - a : Nat) : Rat) + a = b := by exact_mod_cast Nat.sub_add_cancel h
      rw [Nat.sub_eq_zero_of_le h, z]; grind
    · have : ((a - b : Nat) : Rat) + b = a := by exact_mod_cast Nat.sub_add_cancel h
      rw [Nat.sub_eq_zero_of_le h, z]; grind
  have e := d (A + k * S) (l * Q)
  show (((A + k * S - l * Q) * nodeW Q l (A + k * S) : Nat) : Rat) - ((l * Q - (A + k * S)) * nodeW Q l (A + k * S) : Nat) = _
  rw [Rat.natCast_mul, Rat.natCast_mul, n]
  unfold xt
  have e' : ((A + k * S : Nat) : Rat) - (l * Q : Nat) = Q * (t + s * ((k : Rat) - 2) + 1 - l) := by push_cast; rw [hA, hs]; grind
  rw [e'] at e
  generalize t + s * ((k : Rat) - 2) + 1 - l = v at *
  generalize wt v = w
  generalize ((A + k * S - l * Q : Nat) : Rat) = a at *
  generalize ((l * Q - (A + k * S) : Nat) : Rat) = b at *
  rw [show a = b + Q * v by grind]
  grind

theorem missW_at (l : Nat) : (missW Q S A V j l).at y = 24 * ((S : Rat) * S * S * S) * ((Q : Rat) * Q * Q * Q * Q * Q) * miss (fun v => wt (v + 1 - l)) t s x := by
  have n := node_at hQ hs hA l
  have n0 := n 0; have n1 := n 1; have n2 := n 2; have n3 := n 3; have n4 := n 4
  rw [show A + 0 * S = A by omega] at n0; rw [show A + 1 * S = A + S by omega] at n1
  have sd := (side_at (l := l) (from_line hs hA hj hy) h0 h1).1
  unfold missW
  rw [Dif1.at_add, Dif1.at_smul, Dif1.at_neg, Dif1.at_shift, Dif1.at_smul]
  simp only [Nat.mul_eq, Nat.add_eq, Nat.sub_eq]
  rw [sd, from_first hs hA hV hy, comb_at, n0, n1, n2, n3, n4]
  unfold miss through; rw [sum5]
  push_cast
  have e : ∀ (s4 q5 q g w0 w1 w2 w3 w4 l0 l1 l2 l3 l4 : Rat),
      24 * s4 * q * (q5 * g) + -(q * (24 * s4 * (q5 * w0 * l0 + q5 * w1 * l1 + q5 * w2 * l2 + q5 * w3 * l3 + q5 * w4 * l4))) =
      24 * s4 * (q5 * q) * (g - (w0 * l0 + w1 * l1 + w2 * l2 + w3 * l3 + w4 * l4)) := by
    intros s4 q5 q g w0 w1 w2 w3 w4 l0 l1 l2 l3 l4
    rw [show q5 * w0 * l0 + q5 * w1 * l1 + q5 * w2 * l2 + q5 * w3 * l3 + q5 * w4 * l4 = q5 * (w0 * l0 + w1 * l1 + w2 * l2 + w3 * l3 + w4 * l4) by grind]
    generalize w0 * l0 + w1 * l1 + w2 * l2 + w3 * l3 + w4 * l4 = z; grind
  rw [← e]; simp only [Rat.mul_assoc]

theorem missX_at (l : Nat) : (missX Q S A V j l).at y = 24 * ((S : Rat) * S * S * S) * ((Q : Rat) * Q * Q * Q * Q * Q) * miss (fun v => xt (v + 1 - l)) t s x := by
  have n := node_at_x hQ hs hA l
  have n0 := n 0; have n1 := n 1; have n2 := n 2; have n3 := n 3; have n4 := n 4
  rw [show A + 0 * S = A by omega] at n0; rw [show A + 1 * S = A + S by omega] at n1
  have sd := (side_at (l := l) (from_line hs hA hj hy) h0 h1).2
  unfold missX
  rw [Dif1.at_add, Dif1.at_smul, Dif1.at_neg, Dif1.at_shift, Dif1.at_add, Dif1.at_neg]
  simp only [Nat.mul_eq, Nat.add_eq, Nat.sub_eq]
  rw [sd, from_first hs hA hV hy, comb_at, comb_at]
  unfold miss through; rw [sum5]
  have e : ∀ (c a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 l0 l1 l2 l3 l4 : Rat),
      c * (a0 * l0 + a1 * l1 + a2 * l2 + a3 * l3 + a4 * l4) + -(c * (b0 * l0 + b1 * l1 + b2 * l2 + b3 * l3 + b4 * l4)) =
      c * ((a0 - b0) * l0 + (a1 - b1) * l1 + (a2 - b2) * l2 + (a3 - b3) * l3 + (a4 - b4) * l4) := by intros; grind
  rw [e, n0, n1, n2, n3, n4]
  push_cast
  have e : ∀ (s4 q6 g w0 w1 w2 w3 w4 l0 l1 l2 l3 l4 : Rat),
      24 * s4 * (q6 * g) + -(24 * s4 * (q6 * w0 * l0 + q6 * w1 * l1 + q6 * w2 * l2 + q6 * w3 * l3 + q6 * w4 * l4)) =
      24 * s4 * q6 * (g - (w0 * l0 + w1 * l1 + w2 * l2 + w3 * l3 + w4 * l4)) := by intros; grind
  rw [← e]; simp only [Rat.mul_assoc]

/-- the list has all that `gap_between` adds up -/
theorem errors_total : total1 (errors Q S H A V j) y = 24 * ((S : Rat) * S * S * S) * ((Q : Rat) * Q * Q * Q * Q * Q) *
    (fault t s x + 244 * bent s x * (((H : Rat) / Q) * ((H : Rat) / Q)) / 8) := by
  have w := missW_at hQ hs hA hV hj hy h0 h1
  have x' := missX_at hQ hs hA hV hj hy h0 h1
  have q0 : (Q : Rat) ≠ 0 := by have : (0 : Rat) < Q := by exact_mod_cast hQ
                                grind
  have s0 : (0 : Rat) ≤ S := by exact_mod_cast Nat.zero_le S
  have q0' : (0 : Rat) ≤ Q := by exact_mod_cast Nat.zero_le Q
  have h0' : (0 : Rat) ≤ H := by exact_mod_cast Nat.zero_le H
  have c0 : 0 ≤ 24 * ((S : Rat) * S * S * S) * ((Q : Rat) * Q * Q * Q * Q * Q) :=
    Rat.mul_nonneg (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (mul_nonneg3 s0 s0 s0) s0)) (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (mul_nonneg3 q0' q0' q0') q0') q0') q0')
  have r : (Dif1.shift (V - A) (Dif1.smul (488 * (Q * Q * Q * (H * H))) (omegaN S))).at y = 488 * ((Q : Rat) * Q * Q * (H * H)) * ((S : Rat) * S * S * S * S) * MeasureProof.omega x := by
    rw [Dif1.at_shift, Dif1.at_smul, from_first hs hA hV hy, omegaN_at]; push_cast; grind
  unfold errors
  simp only [total1_cons, total1_nil, w, x']
  simp only [Nat.mul_eq, Nat.sub_eq]
  have r0 : 0 ≤ 488 * ((Q : Rat) * Q * Q * (H * H)) * ((S : Rat) * S * S * S * S) :=
    Rat.mul_nonneg (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (mul_nonneg3 q0' q0' q0') (Rat.mul_nonneg h0' h0'))) (Rat.mul_nonneg (Rat.mul_nonneg (mul_nonneg3 s0 s0 s0) s0) s0)
  rw [r, ab_mul_nonneg c0, ab_mul_nonneg c0, ab_mul_nonneg c0, ab_mul_nonneg c0, ab_mul_nonneg c0, ab_mul_nonneg c0, ab_mul_nonneg c0, ab_mul_nonneg c0,
    ab_mul_nonneg r0, bent_eq]
  unfold fault; rw [sum4]
  have e : (H : Rat) = Q * (H / Q) := by rw [Rat.div_def, Rat.mul_comm (H : Rat), ← Rat.mul_assoc, Rat.mul_inv_cancel _ q0, Rat.one_mul]
  have e' : 488 * ((Q : Rat) * Q * Q * (H * H)) * ((S : Rat) * S * S * S * S) =
      24 * ((S : Rat) * S * S * S) * ((Q : Rat) * Q * Q * Q * Q * Q) * (61 / 3 * (s * ((H / Q) * (H / Q)))) := by
    generalize (H : Rat) / Q = h' at *
    generalize hc : (S : Rat) * S * S * S = c
    rw [e, hs]
    grind
  rw [e']
  generalize 24 * ((S : Rat) * S * S * S) * ((Q : Rat) * Q * Q * Q * Q * Q) = c at *
  grind
end

/-! ## The search -/

/-- the errors between the lines `j - 1` and `j`, for places up to `R` nodes from the middle one, are at most `m` -/
noncomputable def cellOk (Q S H C R m j : Nat) : Bool :=
  let lo := Nat.max (Nat.sub C (Nat.mul R S)) (Nat.mul j Q)
  let hi := Nat.min (Nat.add C (Nat.mul R S)) (Nat.mul (Nat.succ j) Q)
  cond (Nat.ble lo hi) (under1 m 16 (Nat.sub hi lo) ([], []) (errors Q S H (Nat.sub C (Nat.mul 2 S)) lo j)) true

/-- is `fault` at most `p / 100000` at `C`, with what can be between two places that are `H` apart? -/
noncomputable def lineOk (Q S H R p C : Nat) : Bool :=
  let m := Nat.div (Nat.mul (Nat.mul p (Nat.mul 24 (Nat.mul (Nat.mul S S) (Nat.mul S S)))) (Nat.mul (Nat.mul (Nat.mul Q Q) Q) (Nat.mul (Nat.mul Q Q) Q))) 100000
  and (cellOk Q S H C R m 0) (and (cellOk Q S H C R m 1) (cellOk Q S H C R m 2))

/-- the same for all places from `C` up to `C + n H` -/
noncomputable def linesOk (Q S H R p C n : Nat) : Bool := Nat.rec (lineOk Q S H R p C) (fun i r => and r (lineOk Q S H R p (Nat.add C (Nat.mul (Nat.succ i) H)))) n

theorem line_spec {Q S H R p C : Nat} (hQ : 0 < Q) (hS : 0 < S) (h1 : 2 * S ≤ C) (h2 : C + 2 * S ≤ 3 * Q) (hR : R ≤ 2) (hu : lineOk Q S H R p C = true)
    {t s x : Rat} (ht : (C : Rat) = Q * (t + 1)) (hs : (S : Rat) = Q * s) (x0 : -(R : Rat) ≤ x) (x1 : x ≤ R) :
    fault t s x + 244 * bent s x * (((H : Rat) / Q) * ((H : Rat) / Q)) / 8 ≤ (p : Rat) / 100000 := by
  have q0 : (0 : Rat) < Q := by exact_mod_cast hQ
  have s0 : (0 : Rat) < S := by exact_mod_cast hS
  have R2 : (R : Rat) ≤ 2 := by exact_mod_cast hR
  -- the place in whole numbers
  generalize hV : (C : Rat) + S * x = V
  have hv : V = Q * (t + s * x + 1) := by rw [← hV, ht, hs]; grind
  have m1 := Rat.mul_le_mul_of_nonneg_left x1 (Rat.le_of_lt s0)
  have m2 := Rat.mul_le_mul_of_nonneg_left x0 (Rat.le_of_lt s0)
  have m3 := Rat.mul_le_mul_of_nonneg_left R2 (Rat.le_of_lt s0)
  have h1' : ((2 * S : Nat) : Rat) ≤ C := by exact_mod_cast h1
  have h2' : ((C + 2 * S : Nat) : Rat) ≤ (3 * Q : Nat) := by exact_mod_cast h2
  push_cast at h1' h2'
  have V0 : 0 ≤ V := by grind
  have V3 : V ≤ 3 * Q := by grind
  have hRS : R * S ≤ C := Nat.le_trans (Nat.mul_le_mul_right S hR) h1
  have eRS : ((C - R * S : Nat) : Rat) = C - R * S := by
    have : ((C - R * S : Nat) : Rat) + (R * S : Nat) = C := by exact_mod_cast Nat.sub_add_cancel hRS
    push_cast at this; grind
  have hA : ((C - 2 * S : Nat) : Rat) = Q * (t - 2 * s + 1) := by
    have : ((C - 2 * S : Nat) : Rat) + (2 * S : Nat) = C := by exact_mod_cast Nat.sub_add_cancel h1
    push_cast at this; rw [ht, hs] at this; grind
  obtain ⟨m, hm, hu⟩ : ∃ m : Nat, (m : Rat) * 100000 ≤ 24 * ((S : Rat) * S * S * S) * ((Q : Rat) * Q * Q * Q * Q * Q) * p ∧
      (cellOk Q S H C R m 0 = true ∧ cellOk Q S H C R m 1 = true ∧ cellOk Q S H C R m 2 = true) := by
    refine ⟨_, ?_, by unfold lineOk at hu; rw [Bool.and_eq_true, Bool.and_eq_true] at hu; exact hu⟩
    generalize hN : Nat.mul (Nat.mul p (Nat.mul 24 (Nat.mul (Nat.mul S S) (Nat.mul S S)))) (Nat.mul (Nat.mul (Nat.mul Q Q) Q) (Nat.mul (Nat.mul Q Q) Q)) = N
    have e1 : (N : Rat) = 24 * ((S : Rat) * S * S * S) * ((Q : Rat) * Q * Q * Q * Q * Q) * p := by rw [← hN]; simp only [Nat.mul_eq]; push_cast; grind
    have d : ((N / 100000 * 100000 : Nat) : Rat) ≤ N := by exact_mod_cast Nat.div_mul_le_self _ _
    rw [Rat.natCast_mul] at d
    rw [← e1]; exact d
  -- its lattice cell
  have cell : ∀ j : Nat, cellOk Q S H C R m j = true → (j : Rat) * Q ≤ V → V ≤ (j + 1) * Q →
      fault t s x + 244 * bent s x * (((H : Rat) / Q) * ((H : Rat) / Q)) / 8 ≤ (p : Rat) / 100000 := by
    intro j hj j0 j1
    unfold cellOk at hj
    dsimp only at hj
    have lo : ((max (C - R * S) (j * Q) : Nat) : Rat) ≤ V := by
      rcases Nat.le_total (C - R * S) (j * Q) with h | h
      · rw [Nat.max_eq_right h]; push_cast; exact j0
      · rw [Nat.max_eq_left h, eRS]; grind
    have hi : V ≤ ((min (C + R * S) ((j + 1) * Q) : Nat) : Rat) := by
      rcases Nat.le_total (C + R * S) ((j + 1) * Q) with h | h
      · rw [Nat.min_eq_left h]; push_cast; grind
      · rw [Nat.min_eq_right h]; push_cast; exact j1
    have le : max (C - R * S) (j * Q) ≤ min (C + R * S) ((j + 1) * Q) := by exact_mod_cast Rat.le_trans lo hi
    rw [show Nat.ble (Nat.max (Nat.sub C (Nat.mul R S)) (Nat.mul j Q)) (Nat.min (Nat.add C (Nat.mul R S)) (Nat.mul (Nat.succ j) Q)) = true from Nat.ble_eq_true_of_le le, Bool.cond_true] at hj
    have hj : under1 m 16 (min (C + R * S) ((j + 1) * Q) - max (C - R * S) (j * Q)) ([], [])
      (errors Q S H (C - 2 * S) (max (C - R * S) (j * Q)) j) = true := hj
    have len : ((min (C + R * S) ((j + 1) * Q) - max (C - R * S) (j * Q) : Nat) : Rat) + (max (C - R * S) (j * Q) : Nat) = (min (C + R * S) ((j + 1) * Q) : Nat) := by
      exact_mod_cast Nat.sub_add_cancel le
    have r := total1_le hj (x := V - (max (C - R * S) (j * Q) : Nat)) (by grind) (by grind)
    have a : C - 2 * S ≤ max (C - R * S) (j * Q) := Nat.le_trans (Nat.sub_le_sub_left (Nat.mul_le_mul_right S hR) C) (Nat.le_max_left _ _)
    have div : ∀ {a b : Rat}, (Q : Rat) * a ≤ Q * b → a ≤ b := le_of_mul_le q0
    have e := errors_total (H := H) (j := j) hQ hs hA a (Nat.le_max_right _ _) (y := V - (max (C - R * S) (j * Q) : Nat)) (x := x) (by rw [← hv]; grind)
      (div (by rw [← hv]; grind)) (div (by rw [← hv]; grind))
    have z : Dif1.at ([], []) (V - (max (C - R * S) (j * Q) : Nat)) = 0 := by show (0 : Rat) - 0 = 0; grind
    rw [z, Rat.zero_add, e] at r
    generalize fault t s x + 244 * bent s x * (((H : Rat) / Q) * ((H : Rat) / Q)) / 8 = g at *
    -- and without the factor
    have c0' : 0 < 24 * ((S : Rat) * S * S * S) * ((Q : Rat) * Q * Q * Q * Q * Q) :=
      Rat.mul_pos (Rat.mul_pos (by decide) (Rat.mul_pos (Rat.mul_pos (Rat.mul_pos s0 s0) s0) s0)) (Rat.mul_pos (Rat.mul_pos (Rat.mul_pos (Rat.mul_pos (Rat.mul_pos q0 q0) q0) q0) q0) q0)
    generalize 24 * ((S : Rat) * S * S * S) * ((Q : Rat) * Q * Q * Q * Q * Q) = c at *
    have f : c * (g * 100000) ≤ c * p := by grind
    have := le_of_mul_le c0' f
    grind
  have z0 : ((0 : Nat) : Rat) = 0 := rfl
  have z1 : ((1 : Nat) : Rat) = 1 := rfl
  have z2 : ((2 : Nat) : Rat) = 2 := rfl
  rcases Rat.le_total (a := V) (b := (Q : Rat)) with h | h
  · exact cell 0 hu.1 (by rw [z0]; grind) (by rw [z0]; grind)
  · rcases Rat.le_total (a := V) (b := 2 * (Q : Rat)) with h' | h'
    · exact cell 1 hu.2.1 (by rw [z1]; grind) (by rw [z1]; grind)
    · exact cell 2 hu.2.2 (by rw [z2]; grind) (by rw [z2]; grind)

end MeasureProof
