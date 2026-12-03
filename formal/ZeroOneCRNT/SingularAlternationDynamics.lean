module

public import ZeroOneCRNT.SingularAlternationWitness
public import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

set_option linter.style.header false

/-!
# Multiplicity and linearization for the singular alternation witness

The projected numerator uses the field divided by 4,000 as in manuscript §7.3.
The middle-point characteristic polynomial and the outer Routh–Hurwitz
conditions use the original integer-rate field.
-/

@[expose] public section

namespace ZeroOneCRNT.SingularAlternationDynamics

open Polynomial SingularAlternationWitness
open scoped Matrix

noncomputable def quadraticPolynomial : ℝ[X] :=
  C 2240 * X ^ 2 - C 2784 * X + C 525

/-- The numerator after reconstructing x and y and multiplying the normalized
third residual by the square of the reconstruction denominator. -/
noncomputable def projectedNumerator : ℝ[X] :=
  (C (-1 / 400) * quadraticPolynomial) * (X - C 1) ^ 3

theorem projectedNumerator_eval (z : ℝ) :
    projectedNumerator.eval z = SingularAlternationWitness.denominator z ^ 2 *
      ((f rates (point z)).2.2 / 4000) := by
  rw [physical_reconstruction]
  have hd := (denominator_pos z).ne'
  norm_num [projectedNumerator, quadraticPolynomial, quadratic]
  field_simp [hd]
  ring

theorem projectedNumerator_rootMultiplicity_one : projectedNumerator.rootMultiplicity 1 = 3 := by
  have hnot : ¬ (C (-1 / 400) * quadraticPolynomial).IsRoot 1 := by
    norm_num [Polynomial.IsRoot, quadraticPolynomial]
  have hne : C (-1 / 400) * quadraticPolynomial ≠ 0 := by
    intro h
    apply hnot
    simp [h, Polynomial.IsRoot]
  rw [projectedNumerator, rootMultiplicity_mul_X_sub_C_pow hne,
    rootMultiplicity_eq_zero hnot, zero_add]

/-- The transverse factor is in physical time: relative to the normalized
quadratic its linear coefficient is multiplied by 4,000 and its constant
coefficient by 4,000 squared. -/
noncomputable def physicalTransversePolynomial : ℝ[X] :=
  X ^ 2 + C 107700 * X + C 1890712000

theorem physical_middle_charpoly :
    (J_f rates (40, 20, 1)).charpoly = physicalTransversePolynomial * X := by
  have ha : rhA1 (J_f rates (40, 20, 1)) = 107700 := by
    rw [physical_jacobian]
    norm_num [rhA1, jacobian, Matrix.trace, Fin.sum_univ_succ, Matrix.smul_apply, smul_eq_mul]
  have hb : rhA2 (J_f rates (40, 20, 1)) = 1890712000 := by
    rw [physical_jacobian]
    norm_num [rhA2, principalMinors₂, jacobian, Matrix.smul_apply, smul_eq_mul]
  have hc : rhA3 (J_f rates (40, 20, 1)) = 0 := by
    change -detJ_f rates (40, 20, 1) = 0
    rw [physical_det_at_middle, neg_zero]
  rw [charpoly_routhHurwitz, ha, hb, hc]
  simp only [physicalTransversePolynomial, map_zero, add_zero]
  ring

theorem physical_middle_zero_simple :
    ((J_f rates (40, 20, 1)).charpoly).rootMultiplicity 0 = 1 := by
  have hnot : ¬ physicalTransversePolynomial.IsRoot 0 := by
    norm_num [Polynomial.IsRoot, physicalTransversePolynomial]
  have hne : physicalTransversePolynomial ≠ 0 := by
    intro h
    exact hnot (by simp [h, Polynomial.IsRoot])
  rw [physical_middle_charpoly, show (X : ℝ[X]) = (X - C 0) ^ 1 by simp,
    rootMultiplicity_mul_X_sub_C_pow hne, rootMultiplicity_eq_zero hnot, zero_add]

theorem physical_transverse_root_re_neg (w : ℂ)
    (hw : physicalTransversePolynomial.eval₂ _root_.Complex.ofRealHom w = 0) : w.re < 0 := by
  have hw' : w ^ 2 + ((107700 : ℝ) : ℂ) * w + ((1890712000 : ℝ) : ℂ) = 0 := by
    simpa only [physicalTransversePolynomial, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C,
      _root_.Complex.ofRealHom_eq_coe] using hw
  have hre := congrArg _root_.Complex.re hw'
  have him := congrArg _root_.Complex.im hw'
  simp only [pow_succ, pow_zero, one_mul, _root_.Complex.add_re, _root_.Complex.add_im,
    _root_.Complex.mul_re, _root_.Complex.mul_im, _root_.Complex.ofReal_re,
    _root_.Complex.ofReal_im, _root_.Complex.zero_re, _root_.Complex.zero_im] at hre him
  have hr : w.re ^ 2 - w.im ^ 2 + 107700 * w.re + 1890712000 = 0 := by
    linear_combination hre
  have hi : w.im * (2 * w.re + 107700) = 0 := by linear_combination him
  by_contra! hRe
  have ha : 0 < 2 * w.re + 107700 := by linarith only [hRe]
  have him_zero : w.im = 0 := (mul_eq_zero.mp hi).resolve_right ha.ne'
  rw [him_zero, zero_pow (by decide : 2 ≠ 0), sub_zero] at hr
  have hterm : 0 ≤ 107700 * w.re := mul_nonneg (by norm_num) hRe
  linarith only [hr, sq_nonneg w.re, hterm]

theorem physical_middle_nonzero_root_re_neg (w : ℂ) (hne : w ≠ 0)
    (hw : (J_f rates (40, 20, 1)).charpoly.eval₂ _root_.Complex.ofRealHom w = 0) : w.re < 0 := by
  rw [physical_middle_charpoly, eval₂_mul, eval₂_X] at hw
  exact physical_transverse_root_re_neg w ((mul_eq_zero.mp hw).resolve_right hne)

/-- The exact set of positive equilibria has two outer members. Each satisfies
strict Routh–Hurwitz for the physical Jacobian. -/
theorem physical_outer_routhHurwitz {u : State} (hpos : Positive u)
    (hf : f rates u = (0, 0, 0)) (hne : u ≠ (40, 20, 1)) :
    RouthHurwitzStable (J_f rates u) := by
  obtain ⟨hnonneg, _, _, lower, upper, _, _, hcoverage, hleft, _, hright⟩ :=
    exists_exact_singular_alternation_witness
  have hdet : detJ_f rates u < 0 := by
    rcases (hcoverage u).mp ⟨hpos, hf⟩ with h | h | h
    · rw [h]
      exact hleft
    · exact (hne h).elim
    · rw [h]
      exact hright
  obtain ⟨p, hfield, hJ⟩ := sound_49_to_21 rates hnonneg
  rw [← hJ]
  exact neg_det_implies_routhHurwitz p u ⟨hpos, hfield ▸ hf⟩
    (by simpa only [detJ_f, ← hJ] using hdet)

/-- The coefficient of (z − 1)³ in the normalized reconstructed residual. -/
theorem normalized_residual_cubic_factor_at_one :
    -quadratic 1 / (400 * SingularAlternationWitness.denominator 1 ^ 2) = 19 := by
  norm_num [quadratic, SingularAlternationWitness.denominator]

/-- Algebraic data for the cubic invariance equation. Here L is the (x,y) block
of the pair (f₁ + f₃, f₂) in normalized time. In coordinates
u = (x,y) − φ(z), the coupling vector is v = φ′(1) + (1,0), because the
physical first component is obtained by subtracting f₃ from f₁ + f₃.
The equation M h = 19 v gives the proposed transverse cubic correction.
The two final equalities give its scalar coefficient in normalized and
physical time, conditional on a center-manifold reduction theorem. -/
theorem center_cubic_coefficient_algebra :
    let L : Matrix (Fin 2) (Fin 2) ℝ := !![-7 / 2, 139 / 20; 1, -2]
    let b : Fin 2 → ℝ := ![1 / 40, 119 / 2000]
    let v : Fin 2 → ℝ := ![381, 200]
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![-521 / 40, -31439 / 2000; -4, -139 / 10]
    ∃ h : Fin 2 → ℝ, (∀ i j, M i j = L i j - v i * b j) ∧
      L.det = 1 / 20 ∧ M.det = 236339 / 2000 ∧
      M *ᵥ h = (19 : ℝ) • v ∧
      19 + b ⬝ᵥ h = 1900 / 236339 ∧
      4000 * (19 + b ⬝ᵥ h) = 7600000 / 236339 := by
  dsimp only
  refine ⟨![-81776000 / 236339, -41078000 / 236339], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num
  · norm_num [Matrix.det_fin_two]
  · norm_num [Matrix.det_fin_two]
  · funext i
    fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Pi.smul_apply,
      smul_eq_mul]
  · norm_num [dotProduct, Fin.sum_univ_succ]
  · norm_num [dotProduct, Fin.sum_univ_succ]

end ZeroOneCRNT.SingularAlternationDynamics
