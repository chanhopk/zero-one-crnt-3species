module

public import ZeroOneCRNT.WitnessM5
public import Mathlib.Analysis.Calculus.Deriv.Pow

set_option linter.style.header false

/-! Exact certificates for the specified eight- and seven-reaction networks. -/

@[expose] public section

namespace ZeroOneCRNT

open scoped BigOperators
open RatInterval

/-- C → A, B → AC, BC → ∅, A → ∅, AC → ABC, AB → ABC, ∅ → C, AC → C. -/
def m8Reaction (i : Fin 8) : StdReaction :=
  (![⟨(3, 1), by decide⟩, ⟨(2, 5), by decide⟩, ⟨(6, 0), by decide⟩, ⟨(1, 0), by decide⟩,
    ⟨(5, 7), by decide⟩, ⟨(4, 7), by decide⟩, ⟨(0, 3), by decide⟩, ⟨(5, 3), by decide⟩] :
    Fin 8 → StdReaction) i

/-- C → A, B → AC, BC → ∅, A → ∅, AC → ABC, AB → ABC, AC → B. -/
def m7Reaction (i : Fin 7) : StdReaction :=
  (![⟨(3, 1), by decide⟩, ⟨(2, 5), by decide⟩, ⟨(6, 0), by decide⟩, ⟨(1, 0), by decide⟩,
    ⟨(5, 7), by decide⟩, ⟨(4, 7), by decide⟩, ⟨(5, 2), by decide⟩] : Fin 7 → StdReaction) i

def m8RateList : Fin 8 → ℝ := ![1, 60, 7, 54, 12, 12, 1, 1]
def m7RateList : Fin 7 → ℝ := ![1, 199, 56, 115, 61, 55, 1]

noncomputable def m8Rates : StdReaction → ℝ := liftRates m8Reaction m8RateList
noncomputable def m7Rates : StdReaction → ℝ := liftRates m7Reaction m7RateList

theorem liftRates_nonneg {n : ℕ} (r : Fin n → StdReaction) (a : Fin n → ℝ)
    (ha : ∀ i, 0 < a i) (e : StdReaction) : 0 ≤ liftRates r a e := by
  unfold liftRates
  apply Finset.sum_nonneg
  intro i _
  split
  · exact (ha i).le
  · rfl

theorem liftRates_support {n : ℕ} (r : Fin n → StdReaction) (a : Fin n → ℝ)
    (hr : Function.Injective r) (ha : ∀ i, 0 < a i) :
    Function.support (liftRates r a) = Set.range r := by
  ext e
  change liftRates r a e ≠ 0 ↔ e ∈ Set.range r
  by_cases he : e ∈ Set.range r
  · obtain ⟨i, rfl⟩ := he
    have h : liftRates r a (r i) = a i := by simp [liftRates, hr.eq_iff]
    simp [h, (ha i).ne']
  · have h : liftRates r a e = 0 := by
      unfold liftRates
      apply Finset.sum_eq_zero
      intro i _
      simp [show e ≠ r i from fun eq => he ⟨i, eq.symm⟩]
    simp [h, he]

theorem liftRates_card {n : ℕ} (r : Fin n → StdReaction) (a : Fin n → ℝ)
    (hr : Function.Injective r) (ha : ∀ i, 0 < a i) :
    Nat.card (Function.support (liftRates r a)) = n := by
  rw [liftRates_support r a hr ha]
  simpa using (Nat.card_congr (Equiv.ofInjective r hr)).symm

private theorem m8RateList_pos (i : Fin 8) : 0 < m8RateList i := by
  fin_cases i <;> norm_num [m8RateList]

private theorem m7RateList_pos (i : Fin 7) : 0 < m7RateList i := by
  fin_cases i <;> norm_num [m7RateList]

theorem m8_support_card : Nat.card (Function.support m8Rates) = 8 :=
  liftRates_card m8Reaction m8RateList (by decide) m8RateList_pos

theorem m7_support_card : Nat.card (Function.support m7Rates) = 7 :=
  liftRates_card m7Reaction m7RateList (by decide) m7RateList_pos

/-- Parameters in the shared shape of the two vector fields. -/
private structure Shape where
  bRate : ℚ
  bcLoss : ℚ
  aLoss : ℚ
  bGain : ℚ
  cGain : ℚ
  cInput : ℚ
  acLossC : ℚ

private def m8Shape : Shape := ⟨60, 7, 54, 12, 12, 1, 0⟩
private def m7Shape : Shape := ⟨199, 56, 115, 62, 55, 0, 1⟩

private def shapeField (p : Shape) (u : State) : State :=
  let (x, y, z) := u
  (z + p.bRate * y - (p.aLoss + z) * x,
   p.bGain * x * z - (p.bRate + p.bcLoss * z) * y,
   p.cInput + p.bRate * y + p.cGain * x * y - z - p.bcLoss * y * z - p.acLossC * x * z)

private theorem m8_field_eq (u : State) : f m8Rates u = shapeField m8Shape u := by
  obtain ⟨x, y, z⟩ := u
  apply state_ext
  intro i
  simp only [f, coord_fromCoords, m8Rates, mul_assoc, sum_liftRates]
  fin_cases i <;> norm_num [Fin.sum_univ_succ, m8Reaction, m8RateList, net, stoich, present,
    reactantComplex, monomial, shapeField, m8Shape, coord] <;> ring

private theorem m7_field_eq (u : State) : f m7Rates u = shapeField m7Shape u := by
  obtain ⟨x, y, z⟩ := u
  apply state_ext
  intro i
  simp only [f, coord_fromCoords, m7Rates, mul_assoc, sum_liftRates]
  fin_cases i <;> norm_num [Fin.sum_univ_succ, m7Reaction, m7RateList, net, stoich, present,
    reactantComplex, monomial, shapeField, m7Shape, coord] <;> ring

private def jacExpr (p : Shape) : Matrix Species Species (Expr Species) :=
  let c : ℚ → Expr Species := Expr.const
  let x := Expr.var 0
  let y := Expr.var 1
  let z := Expr.var 2
  !![-(c p.aLoss + z), c p.bRate, c 1 - x;
     c p.bGain * z, -(c p.bRate + c p.bcLoss * z), c p.bGain * x - c p.bcLoss * y;
     c p.cGain * y - c p.acLossC * z, c p.bRate + c p.cGain * x - c p.bcLoss * z,
       -(c 1 + c p.bcLoss * y + c p.acLossC * x)]

private noncomputable def shapeJac (p : Shape) (u : State) : Matrix Species Species ℝ :=
  fun i j => Expr.eval (coord u) (jacExpr p i j)

private theorem m8_jac_eq (u : State) : J_f m8Rates u = shapeJac m8Shape u := by
  ext i j
  simp only [J_f, m8Rates, mul_assoc, sum_liftRates, shapeJac]
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.sum_univ_succ, m8Reaction, m8RateList, net, stoich, present, reactantComplex,
      dMonomial, jacExpr, m8Shape, coord] <;> ring

private theorem m7_jac_eq (u : State) : J_f m7Rates u = shapeJac m7Shape u := by
  ext i j
  simp only [J_f, m7Rates, mul_assoc, sum_liftRates, shapeJac]
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.sum_univ_succ, m7Reaction, m7RateList, net, stoich, present, reactantComplex,
      dMonomial, jacExpr, m7Shape, coord] <;> ring

private def shapeDenominator (p : Shape) (z : ℝ) : ℝ :=
  (p.aLoss + z) * (p.bRate + p.bcLoss * z) - p.bRate * p.bGain * z

private def xNumerator (p : Shape) (z : ℝ) : ℝ := z * (p.bRate + p.bcLoss * z)

private def yNumerator (p : Shape) (z : ℝ) : ℝ := p.bGain * z ^ 2

private noncomputable def reconstruct (p : Shape) (z : ℝ) : State :=
  (xNumerator p z / shapeDenominator p z, yNumerator p z / shapeDenominator p z, z)

private def eliminant (p : Shape) (z : ℝ) : ℝ :=
  let d := shapeDenominator p z
  let x := xNumerator p z
  let y := yNumerator p z
  ((p.cInput : ℝ) - z) * d ^ 2 + ((p.bRate : ℝ) - p.bcLoss * z) * y * d +
    (p.cGain : ℝ) * x * y - (p.acLossC : ℝ) * x * z * d

private theorem reconstruction_eq (p : Shape) (z : ℝ) (hd : shapeDenominator p z ≠ 0) :
    shapeField p (reconstruct p z) = (0, 0, eliminant p z / shapeDenominator p z ^ 2) := by
  apply state_ext
  intro i
  fin_cases i <;> simp [coord, shapeField, reconstruct, eliminant] <;>
    field_simp [hd] <;> simp [xNumerator, yNumerator, shapeDenominator] <;> ring

def m8Denominator (z : ℝ) : ℝ := 7 * z ^ 2 - 282 * z + 3240

def m7Denominator (z : ℝ) : ℝ := 56 * z ^ 2 - 5699 * z + 22885

theorem m8Denominator_pos (z : ℝ) : 0 < m8Denominator z := by
  unfold m8Denominator
  nlinarith only [sq_nonneg (7 * z - 141)]

private theorem m8_denominator_eq (z : ℝ) : shapeDenominator m8Shape z = m8Denominator z := by
  norm_num [shapeDenominator, m8Shape, m8Denominator]
  ring

private theorem m7_denominator_eq (z : ℝ) : shapeDenominator m7Shape z = m7Denominator z := by
  norm_num [shapeDenominator, m7Shape, m7Denominator]
  ring

def m8Polynomial (z : ℝ) : ℝ :=
  -637 * z ^ 5 + 33733 * z ^ 4 - 595392 * z ^ 3 + 4285044 * z ^ 2 -
    12324960 * z + 10497600

def m7Polynomial (z : ℝ) : ℝ :=
  -200704 * z ^ 5 + 21615104 * z ^ 4 - 184281572 * z ^ 3 + 538644245 * z ^ 2 - 523723225 * z

private theorem m8_eliminant_eq (z : ℝ) : eliminant m8Shape z = m8Polynomial z := by
  unfold eliminant
  rw [m8_denominator_eq]
  norm_num [m8Denominator, xNumerator, yNumerator, m8Polynomial, m8Shape]
  ring

private theorem m7_eliminant_eq (z : ℝ) : eliminant m7Shape z = m7Polynomial z := by
  unfold eliminant
  rw [m7_denominator_eq]
  norm_num [m7Denominator, xNumerator, yNumerator, m7Polynomial, m7Shape]
  ring

noncomputable def m8Point (z : ℝ) : State :=
  (z * (60 + 7 * z) / m8Denominator z, 12 * z ^ 2 / m8Denominator z, z)

private def m8Derivative (z : ℝ) : ℝ :=
  -3185 * z ^ 4 + 134932 * z ^ 3 - 1786176 * z ^ 2 + 8570088 * z - 12324960

private theorem m8_hasDerivAt (z : ℝ) : HasDerivAt m8Polynomial (m8Derivative z) z := by
  have h₅ := (hasDerivAt_pow 5 z).const_mul (-637 : ℝ)
  have h₄ := (hasDerivAt_pow 4 z).const_mul (33733 : ℝ)
  have h₃ := (hasDerivAt_pow 3 z).const_mul (595392 : ℝ)
  have h₂ := (hasDerivAt_pow 2 z).const_mul (4285044 : ℝ)
  have h₁ := (hasDerivAt_id' z).const_mul (12324960 : ℝ)
  have h₀ := hasDerivAt_const z (10497600 : ℝ)
  convert (((((h₅.fun_add h₄).fun_sub h₃).fun_add h₂).fun_sub h₁).fun_add h₀) using 1
  · rfl
  · norm_num [m8Derivative]
    ring

/-- At a reconstructed root, the determinant of the original Jacobian is P′/D. -/
theorem m8_det_eq_of_root (z : ℝ) (hz : m8Polynomial z = 0) :
    detJ_f m8Rates (m8Point z) = deriv m8Polynomial z / m8Denominator z := by
  have hd := (m8Denominator_pos z).ne'
  have identity :
      m8Denominator z ^ 2 * detJ_f m8Rates (m8Point z) =
        m8Denominator z * m8Derivative z + (564 - 28 * z) * m8Polynomial z := by
    rw [detJ_f, m8_jac_eq, Matrix.det_fin_three]
    norm_num [shapeJac, jacExpr, coord, m8Shape, m8Point]
    field_simp [hd]
    unfold m8Denominator m8Derivative m8Polynomial
    ring
  rw [hz, mul_zero, add_zero] at identity
  rw [(m8_hasDerivAt z).deriv]
  apply (eq_div_iff hd).mpr
  apply mul_left_cancel₀ hd
  calc
    _ = m8Denominator z ^ 2 * detJ_f m8Rates (m8Point z) := by ring
    _ = _ := identity

private def bracket (lower : ℚ) : RatInterval :=
  ⟨lower / 100000000, (lower + 1) / 100000000⟩

private def m8Box (i : Fin 5) : RatInterval :=
  bracket (![143951372, 430958002, 719563719, 1443315728, 2557815573] i)

private def m7Box (i : Fin 4) : RatInterval :=
  bracket (![241832323, 325614249, 335871094, 9866325189] i)

theorem root_in_box (P : ℝ → ℝ) (hc : Continuous P) (b : RatInterval)
    (hab : b.lo ≤ b.hi)
    (h : P b.lo ≤ 0 ∧ 0 ≤ P b.hi ∨ P b.hi ≤ 0 ∧ 0 ≤ P b.lo) :
    ∃ z, b.Contains z ∧ P z = 0 := by
  have hle : (b.lo : ℝ) ≤ b.hi := Rat.cast_le.mpr hab
  rcases h with h | h
  · exact intermediate_value_Icc hle hc.continuousOn h
  · exact intermediate_value_Icc' hle hc.continuousOn h

private theorem m8_roots (i : Fin 5) : ∃ z, (m8Box i).Contains z ∧ m8Polynomial z = 0 := by
  have hc : Continuous m8Polynomial := by unfold m8Polynomial; fun_prop
  apply root_in_box _ hc
  · fin_cases i <;> norm_num [m8Box, bracket]
  · fin_cases i <;> norm_num [m8Box, bracket, m8Polynomial]

private theorem m7_roots (i : Fin 4) : ∃ z, (m7Box i).Contains z ∧ m7Polynomial z = 0 := by
  have hc : Continuous m7Polynomial := by unfold m7Polynomial; fun_prop
  apply root_in_box _ hc
  · fin_cases i <;> norm_num [m7Box, bracket]
  · fin_cases i <;> norm_num [m7Box, bracket, m7Polynomial]

private theorem m8_boxes_ordered (i j : Fin 5) (h : i < j) : (m8Box i).hi < (m8Box j).lo := by
  revert i j
  decide +kernel

private theorem m7_boxes_ordered (i j : Fin 4) (h : i < j) : (m7Box i).hi < (m7Box j).lo := by
  revert i j
  decide +kernel

private def denExpr (p : Shape) : Expr Unit :=
  let z := Expr.var ()
  Expr.const p.bcLoss * z * z + Expr.const (p.aLoss * p.bcLoss + p.bRate - p.bRate * p.bGain) * z +
    Expr.const (p.aLoss * p.bRate)

private def nxExpr (p : Shape) : Expr Unit :=
  let z := Expr.var ()
  z * (Expr.const p.bRate + Expr.const p.bcLoss * z)

private def nyExpr (p : Shape) : Expr Unit :=
  let z := Expr.var ()
  Expr.const p.bGain * z * z

private theorem eval_denExpr (p : Shape) (z : ℝ) :
    Expr.eval (fun _ => z) (denExpr p) = shapeDenominator p z := by
  simp [denExpr, shapeDenominator, Rat.cast_add, Rat.cast_sub, Rat.cast_mul]
  ring

private theorem eval_nxExpr (p : Shape) (z : ℝ) :
    Expr.eval (fun _ => z) (nxExpr p) = xNumerator p z := by
  simp [nxExpr, xNumerator]

private theorem eval_nyExpr (p : Shape) (z : ℝ) :
    Expr.eval (fun _ => z) (nyExpr p) = yNumerator p z := by
  simp [nyExpr, yNumerator, pow_two, mul_assoc]

def divideByPositive (a b : RatInterval) : RatInterval :=
  a.mul ⟨b.hi⁻¹, b.lo⁻¹⟩

theorem contains_divideByPositive {a b : RatInterval} {x y : ℝ}
    (hx : a.Contains x) (hy : b.Contains y) (hb : 0 < b.lo) :
    (divideByPositive a b).Contains (x / y) := by
  rw [div_eq_mul_inv]
  apply RatInterval.contains_mul hx
  have hlo : 0 < (b.lo : ℝ) := Rat.cast_pos.mpr hb
  have hp := hlo.trans_le hy.1
  have hhi := hp.trans_le hy.2
  constructor
  · simpa only [Rat.cast_inv] using (inv_le_inv₀ hhi hp).mpr hy.2
  · simpa only [Rat.cast_inv] using (inv_le_inv₀ hp hlo).mpr hy.1

private def denominatorBox (p : Shape) (b : RatInterval) : RatInterval :=
  Expr.bounds (fun _ => b) (denExpr p)

private def coordinateBoxes (p : Shape) (b : RatInterval) (i : Species) : RatInterval :=
  let d := denominatorBox p b
  ![divideByPositive (Expr.bounds (fun _ => b) (nxExpr p)) d,
    divideByPositive (Expr.bounds (fun _ => b) (nyExpr p)) d, b] i

private theorem denominator_enclosure (p : Shape) {b : RatInterval} {z : ℝ}
    (hz : b.Contains z) : (denominatorBox p b).Contains (shapeDenominator p z) := by
  simpa only [denominatorBox, eval_denExpr] using Expr.bounds_sound _ _ (fun _ => hz) (denExpr p)

private theorem coordinate_enclosures (p : Shape) {b : RatInterval} {z : ℝ}
    (hz : b.Contains z) (hd : 0 < (denominatorBox p b).lo) (i : Species) :
    (coordinateBoxes p b i).Contains (coord (reconstruct p z) i) := by
  have hden := denominator_enclosure p hz
  have hx := Expr.bounds_sound _ _ (fun _ => hz) (nxExpr p)
  have hy := Expr.bounds_sound _ _ (fun _ => hz) (nyExpr p)
  rw [eval_nxExpr] at hx
  rw [eval_nyExpr] at hy
  fin_cases i
  · exact contains_divideByPositive hx hden hd
  · exact contains_divideByPositive hy hden hd
  · exact hz

namespace RatInterval

/-- Evaluate every Jacobian entry at the given state. -/
noncomputable def evalJacobian (J : Matrix Species Species (Expr Species)) (u : State) :
    Matrix Species Species ℝ :=
  fun i j => Expr.eval (coord u) (J i j)

def negativeTraceExpr (J : Matrix Species Species (Expr Species)) : Expr Species :=
  -(J 0 0 + J 1 1 + J 2 2)

def jacobianDetExpr (J : Matrix Species Species (Expr Species)) : Expr Species :=
  J 0 0 * J 1 1 * J 2 2 - J 0 0 * J 1 2 * J 2 1 -
    J 0 1 * J 1 0 * J 2 2 + J 0 1 * J 1 2 * J 2 0 +
    J 0 2 * J 1 0 * J 2 1 - J 0 2 * J 1 1 * J 2 0

def routhHurwitzMarginExpr (J : Matrix Species Species (Expr Species)) : Expr Species :=
  negativeTraceExpr J * principalMinors₂ J + jacobianDetExpr J

private theorem eval_negativeTraceExpr (J : Matrix Species Species (Expr Species)) (u : State) :
    Expr.eval (coord u) (negativeTraceExpr J) = rhA1 (evalJacobian J u) := by
  simp [negativeTraceExpr, rhA1, evalJacobian, Matrix.trace, Matrix.diag, Fin.sum_univ_succ,
    add_assoc]

private theorem eval_principalMinors (J : Matrix Species Species (Expr Species)) (u : State) :
    Expr.eval (coord u) (principalMinors₂ J) = rhA2 (evalJacobian J u) := by
  simp [rhA2, principalMinors₂, evalJacobian]

private theorem eval_jacobianDetExpr (J : Matrix Species Species (Expr Species)) (u : State) :
    Expr.eval (coord u) (jacobianDetExpr J) = (evalJacobian J u).det := by
  rw [Matrix.det_fin_three]
  simp [jacobianDetExpr, evalJacobian]

private theorem eval_routhHurwitzMargin (J : Matrix Species Species (Expr Species)) (u : State) :
    Expr.eval (coord u) (routhHurwitzMarginExpr J) =
      rhA1 (evalJacobian J u) * rhA2 (evalJacobian J u) + (evalJacobian J u).det := by
  simp only [routhHurwitzMarginExpr, Expr.eval_add, Expr.eval_mul, eval_negativeTraceExpr,
    eval_principalMinors, eval_jacobianDetExpr]

/-- Sufficient rational endpoint tests for the determinant sign and Routh–Hurwitz classification. -/
def jacobianBoxChecks (J : Matrix Species Species (Expr Species))
    (B : Species → RatInterval) (stable : Bool) : Prop :=
  if stable then
    (Expr.bounds B (jacobianDetExpr J)).hi < 0 ∧
    0 < (Expr.bounds B (negativeTraceExpr J)).lo ∧ 0 < (Expr.bounds B (principalMinors₂ J)).lo ∧
    0 < (Expr.bounds B (routhHurwitzMarginExpr J)).lo
  else 0 < (Expr.bounds B (jacobianDetExpr J)).lo

theorem jacobianBoxChecks_sound (J : Matrix Species Species (Expr Species)) (u : State)
    (B : Species → RatInterval) (hcoords : ∀ i, (B i).Contains (coord u i)) {stable : Bool}
    (hs : jacobianBoxChecks J B stable) :
    (if stable then (evalJacobian J u).det < 0 else 0 < (evalJacobian J u).det) ∧
      (RouthHurwitzStable (evalJacobian J u) ↔ stable = true) := by
  let M := evalJacobian J u
  have eval (e : Expr Species) := Expr.bounds_sound (coord u) B hcoords e
  have hdet := eval (jacobianDetExpr J)
  rw [eval_jacobianDetExpr] at hdet
  cases stable
  · have hpos : 0 < M.det := RatInterval.positive hdet hs
    refine ⟨hpos, ?_⟩
    constructor
    · intro hr
      exact False.elim ((not_lt_of_gt hpos) (neg_pos.mp hr.2.2.1))
    · intro hf
      cases hf
  · have hneg : M.det < 0 := RatInterval.negative hdet hs.1
    refine ⟨hneg, fun _ => rfl, fun _ => ⟨?_, ?_, neg_pos.mpr hneg, ?_⟩⟩
    · simpa only [eval_negativeTraceExpr] using
        RatInterval.positive (eval (negativeTraceExpr J)) hs.2.1
    · simpa only [eval_principalMinors] using
        RatInterval.positive (eval (principalMinors₂ J)) hs.2.2.1
    · have hm := RatInterval.positive (eval (routhHurwitzMarginExpr J)) hs.2.2.2
      rw [eval_routhHurwitzMargin] at hm
      change -M.det < rhA1 M * rhA2 M
      linarith only [hm]

end RatInterval

/-- Ordered disjoint brackets give distinct reconstructed steady states. -/
theorem exists_ordered_steady_states_from_boxes {n : ℕ} (κ : StdReaction → ℝ)
    (P : ℝ → ℝ) (point : ℝ → State) (hzcoord : ∀ z, (point z).2.2 = z)
    (boxes : Fin n → RatInterval) (stable : Fin n → Bool)
    (hroots : ∀ i, ∃ z, (boxes i).Contains z ∧ P z = 0)
    (ho : ∀ i j, i < j → (boxes i).hi < (boxes j).lo)
    (hpoint : ∀ i z, (boxes i).Contains z → P z = 0 →
      Positive (point z) ∧ f κ (point z) = (0, 0, 0) ∧
      (if stable i then detJ_f κ (point z) < 0 else 0 < detJ_f κ (point z)) ∧
      (RouthHurwitzStable (J_f κ (point z)) ↔ stable i = true)) :
    ∃ u : Fin n → State, Function.Injective u ∧ StrictMono (fun i => (u i).2.2) ∧
      (∀ i, IsNondegeneratePosSS κ (u i)) ∧
      (∀ i, RouthHurwitzStable (J_f κ (u i)) ↔ stable i = true) ∧
      (∀ i, if stable i then detJ_f κ (u i) < 0 else 0 < detJ_f κ (u i)) := by
  choose z hz hzero using hroots
  let u (i : Fin n) := point (z i)
  have hmono : StrictMono (fun i => (u i).2.2) := by
    intro i j hij
    simp only [u, hzcoord]
    exact (hz i).2.trans_lt ((Rat.cast_lt.mpr (ho i j hij)).trans_le (hz j).1)
  have cert (i : Fin n) := hpoint i (z i) (hz i) (hzero i)
  have signs (i : Fin n) := (cert i).2.2.1
  refine ⟨u, fun i j hij => hmono.injective (congrArg (fun v : State => v.2.2) hij),
    hmono, ?_, fun i => (cert i).2.2.2, signs⟩
  intro i
  refine ⟨(cert i).1, (cert i).2.1, ?_⟩
  by_cases hi : stable i = true
  · exact (show detJ_f κ (u i) < 0 from by simpa [hi] using signs i).ne
  · exact (show 0 < detJ_f κ (u i) from by simpa [hi] using signs i).ne'

private def boxChecks (p : Shape) (b : RatInterval) (stable : Bool) : Prop :=
  let B := coordinateBoxes p b
  0 < (denominatorBox p b).lo ∧ (∀ i, 0 < (B i).lo) ∧
    jacobianBoxChecks (jacExpr p) B stable

private def m8Stable (i : Fin 5) : Bool := decide (i.val % 2 = 0)
private def m7Stable (i : Fin 4) : Bool := decide (i.val % 2 = 1)

set_option maxRecDepth 4096 in
private theorem m8_boxes_checked (i : Fin 5) : boxChecks m8Shape (m8Box i) (m8Stable i) := by
  fin_cases i <;> unfold boxChecks jacobianBoxChecks <;> decide +kernel

set_option maxRecDepth 4096 in
private theorem m7_boxes_checked (i : Fin 4) : boxChecks m7Shape (m7Box i) (m7Stable i) := by
  fin_cases i <;> unfold boxChecks jacobianBoxChecks <;> decide +kernel

private theorem roots_from_checks {n : ℕ} (κ : StdReaction → ℝ) (p : Shape)
    (hf : ∀ u, f κ u = shapeField p u) (hJ : ∀ u, J_f κ u = shapeJac p u)
    (P : ℝ → ℝ) (hP : ∀ z, eliminant p z = P z)
    (boxes : Fin n → RatInterval) (stable : Fin n → Bool)
    (hroots : ∀ i, ∃ z, (boxes i).Contains z ∧ P z = 0)
    (ho : ∀ i j, i < j → (boxes i).hi < (boxes j).lo)
    (hc : ∀ i, boxChecks p (boxes i) (stable i)) :
    ∃ u : Fin n → State, Function.Injective u ∧ StrictMono (fun i => (u i).2.2) ∧
      (∀ i, IsNondegeneratePosSS κ (u i)) ∧
      (∀ i, RouthHurwitzStable (J_f κ (u i)) ↔ stable i = true) ∧
      (∀ i, if stable i then detJ_f κ (u i) < 0 else 0 < detJ_f κ (u i)) := by
  apply exists_ordered_steady_states_from_boxes κ P (reconstruct p) (fun _ => rfl)
    boxes stable hroots ho
  intro i z hz hzero
  obtain ⟨hd, hp, hj⟩ := hc i
  have hcoords := coordinate_enclosures p hz hd
  have hpos := (positive_iff_coord _).mpr (fun j => RatInterval.positive (hcoords j) (hp j))
  have hden := RatInterval.positive (denominator_enclosure p hz) hd
  refine ⟨hpos, ?_, ?_⟩
  · rw [hf, reconstruction_eq p z hden.ne', hP, hzero, zero_div]
  · have heval : shapeJac p (reconstruct p z) = evalJacobian (jacExpr p) (reconstruct p z) := rfl
    simp only [detJ_f, hJ, heval]
    exact jacobianBoxChecks_sound (jacExpr p) (reconstruct p z) (coordinateBoxes p (boxes i))
      hcoords hj

/-- The specified eight reactions realize five nondegenerate positive steady
states. Indices 0, 2 and 4 in increasing z order satisfy Routh–Hurwitz. -/
theorem exists_m8_five_nondeg_pos_ss_tristable :
    (∀ e, 0 ≤ m8Rates e) ∧ Nat.card (Function.support m8Rates) = 8 ∧
    ∃ u : Fin 5 → State, Function.Injective u ∧ StrictMono (fun i => (u i).2.2) ∧
      (∀ i, IsNondegeneratePosSS m8Rates (u i)) ∧
      (∀ i, RouthHurwitzStable (J_f m8Rates (u i)) ↔ i.val % 2 = 0) ∧
      (∀ i, if i.val % 2 = 0 then detJ_f m8Rates (u i) < 0 else 0 < detJ_f m8Rates (u i)) := by
  refine ⟨liftRates_nonneg m8Reaction m8RateList m8RateList_pos, m8_support_card, ?_⟩
  simpa only [m8Stable, decide_eq_true_eq] using
    roots_from_checks m8Rates m8Shape m8_field_eq m8_jac_eq m8Polynomial m8_eliminant_eq
      m8Box m8Stable m8_roots m8_boxes_ordered m8_boxes_checked

/-- The specified seven reactions realize four nondegenerate positive steady
states. Indices 1 and 3 in increasing z order satisfy Routh–Hurwitz. -/
theorem exists_m7_four_nondeg_pos_ss_bistable :
    (∀ e, 0 ≤ m7Rates e) ∧ Nat.card (Function.support m7Rates) = 7 ∧
    ∃ u : Fin 4 → State, Function.Injective u ∧ StrictMono (fun i => (u i).2.2) ∧
      (∀ i, IsNondegeneratePosSS m7Rates (u i)) ∧
      (∀ i, RouthHurwitzStable (J_f m7Rates (u i)) ↔ i.val % 2 = 1) ∧
      (∀ i, if i.val % 2 = 1 then detJ_f m7Rates (u i) < 0 else 0 < detJ_f m7Rates (u i)) := by
  refine ⟨liftRates_nonneg m7Reaction m7RateList m7RateList_pos, m7_support_card, ?_⟩
  simpa only [m7Stable, decide_eq_true_eq] using
    roots_from_checks m7Rates m7Shape m7_field_eq m7_jac_eq m7Polynomial m7_eliminant_eq
      m7Box m7Stable m7_roots m7_boxes_ordered m7_boxes_checked

end ZeroOneCRNT
