import MeasureProof.CellRange

/-! # The numbers in the C code are large enough

What `axisFits` checks for the constants of both kinds of worlds, by calculating it. `near`, `slack` and `rest` are among them. -/

namespace MeasureProof

theorem fit_00 : axisFits (consts 0) 0 = true := by decide +kernel
theorem fit_01 : axisFits (consts 0) 1 = true := by decide +kernel
theorem fit_02 : axisFits (consts 0) 2 = true := by decide +kernel
theorem fit_03 : axisFits (consts 0) 3 = true := by decide +kernel
theorem fit_04 : axisFits (consts 0) 4 = true := by decide +kernel
theorem fit_10 : axisFits (consts 1) 0 = true := by decide +kernel
theorem fit_11 : axisFits (consts 1) 1 = true := by decide +kernel
theorem fit_12 : axisFits (consts 1) 2 = true := by decide +kernel
theorem fit_13 : axisFits (consts 1) 3 = true := by decide +kernel
theorem fit_14 : axisFits (consts 1) 4 = true := by decide +kernel
theorem consts_fit : ∀ lb < 2, ∀ a < 5, axisFits (consts lb) a = true
  | 0, _, 0, _ => fit_00
  | 0, _, 1, _ => fit_01
  | 0, _, 2, _ => fit_02
  | 0, _, 3, _ => fit_03
  | 0, _, 4, _ => fit_04
  | 1, _, 0, _ => fit_10
  | 1, _, 1, _ => fit_11
  | 1, _, 2, _ => fit_12
  | 1, _, 3, _ => fit_13
  | 1, _, 4, _ => fit_14

def linesFit (o : Nat → Pitch) (n : Nat) (T b : Rat) : Bool :=
  (List.range (2 * n)).all (fun i => decide (1 / 2 ≤ amp o i) && decide (amp o i ≤ 10000) && decide (0 ≤ freq o i) && decide (freq o i ≤ 1)) && decide (amps o (2 * n) + linesOff T b o (2 * n) ≤ T) &&
  decide (T ≤ 1048576) && decide (0 ≤ T)

theorem linesFit_spec {o : Nat → Pitch} {n : Nat} {T b : Rat} (h : linesFit o n T b = true) : LinesFit o n T b := by
  unfold linesFit at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  exact ⟨fun i hi => ⟨(h.1.1.1 i hi).1.1.1, (h.1.1.1 i hi).1.1.2⟩, fun i hi => ⟨(h.1.1.1 i hi).1.2, (h.1.1.1 i hi).2⟩, h.1.1.2, h.1.2, h.2⟩

theorem consts_lines : ∀ lb < 2, LinesFit (consts lb).shift (consts lb).ns shiftMost reach := by
  have : ∀ lb < 2, linesFit (consts lb).shift (consts lb).ns shiftMost reach = true := by decide +kernel
  exact fun lb h => linesFit_spec (this lb h)

theorem consts_block : ∀ lb < 2, (blockEst (consts lb)).m + (blockEst (consts lb)).e ≤ 4 := by decide +kernel

theorem ready {w : World} {lb : Nat} (hb : lb < 2) (hk : w.k = consts lb) (hw : w.Ok) {tx tz : Int} (hx : Close tx) (hz : Close tz) {tu tv : Cell → Rat} (h : w.Placed tx tz tu tv) : w.Ready tx tz tu tv :=
  ⟨hw, hk ▸ consts_game lb hb, hk ▸ consts_lines lb hb, hk ▸ consts_block lb hb, hx, hz, h⟩

theorem fits {w : World} {lb : Nat} (hb : lb < 2) (hk : w.k = consts lb) {a : Nat} (ha : a < 5) : AxisFits w.k a := hk ▸ axisFits_spec (consts_fit lb hb a ha)

end MeasureProof
