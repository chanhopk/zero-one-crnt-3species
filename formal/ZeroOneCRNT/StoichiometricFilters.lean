module

public import ZeroOneCRNT.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.DotProduct

set_option linter.style.header false

/-! Soundness of the rank and separating-normal filters for finite reaction lists. -/

@[expose] public section

namespace ZeroOneCRNT

open scoped Matrix BigOperators

variable {ι : Type*} [Fintype ι]

/-- The unweighted stoichiometric matrix has the net reaction vectors as columns. -/
def stoichMatrix (reaction : ι → StdReaction) : Matrix Species ι ℝ :=
  fun i a => net (reaction a) i

noncomputable def reactionFlux (reaction : ι → StdReaction) (rate : ι → ℝ) (u : State) :
    ι → ℝ :=
  fun a => rate a * monomial (reaction a).val.1 u

theorem massAction_eq_stoich_mulVec (reaction : ι → StdReaction) (rate : ι → ℝ) (u : State) :
    coord (f (liftRates reaction rate) u) =
      stoichMatrix reaction *ᵥ reactionFlux reaction rate u := by
  funext i
  simp only [f, coord_fromCoords, mul_assoc, sum_liftRates, Matrix.mulVec, dotProduct, stoichMatrix,
    reactionFlux]
  apply Finset.sum_congr rfl
  intro a _
  rw [mul_left_comm]

omit [Fintype ι] in
theorem reactionFlux_pos (reaction : ι → StdReaction) {rate : ι → ℝ} (hκ : ∀ a, 0 < rate a)
    {u : State} (hu : Positive u) (a : ι) : 0 < reactionFlux reaction rate u a := by
  rw [reactionFlux, monomial_eq_mass_action]
  apply mul_pos (hκ a) (Finset.prod_pos fun i _ => ?_)
  split
  · exact (positive_iff_coord u).mp hu i
  · exact zero_lt_one

theorem stoich_positive_kernel_of_steady_state (reaction : ι → StdReaction) {rate : ι → ℝ}
    (hκ : ∀ a, 0 < rate a) {u : State} (hu : Positive u)
    (hf : f (liftRates reaction rate) u = (0, 0, 0)) :
    ∃ w : ι → ℝ, (∀ a, 0 < w a) ∧ stoichMatrix reaction *ᵥ w = 0 := by
  refine ⟨reactionFlux reaction rate u, reactionFlux_pos reaction hκ hu, ?_⟩
  rw [← massAction_eq_stoich_mulVec, hf]
  funext i
  fin_cases i <;> rfl

/-- Differentiating the monomial fluxes keeps the unweighted stoichiometric
matrix as the left factor of the physical Jacobian. -/
theorem physical_J_eq_stoich_mul (reaction : ι → StdReaction) (rate : ι → ℝ) (u : State) :
    J_f (liftRates reaction rate) u =
      stoichMatrix reaction *
        Matrix.of (fun a j => rate a * dMonomial (reaction a).val.1 u j) := by
  ext i j
  simp only [J_f, mul_assoc, sum_liftRates, Matrix.mul_apply, stoichMatrix, Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro a _
  rw [mul_left_comm]

theorem stoich_surjective_of_det_ne_zero (reaction : ι → StdReaction) (rate : ι → ℝ) (u : State)
    (hdet : detJ_f (liftRates reaction rate) u ≠ 0) :
    Function.Surjective (stoichMatrix reaction).mulVec := by
  have hj : Function.Surjective (J_f (liftRates reaction rate) u).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))
  intro y
  obtain ⟨x, hx⟩ := hj y
  let W : Matrix ι Species ℝ := Matrix.of fun a j => rate a * dMonomial (reaction a).val.1 u j
  refine ⟨W *ᵥ x, ?_⟩
  rw [Matrix.mulVec_mulVec]
  exact (congrArg (fun A : Matrix Species Species ℝ => A *ᵥ x)
    (physical_J_eq_stoich_mul reaction rate u)).symm.trans hx

theorem stoich_rank_three_of_det_ne_zero (reaction : ι → StdReaction) (rate : ι → ℝ) (u : State)
    (hdet : detJ_f (liftRates reaction rate) u ≠ 0) : (stoichMatrix reaction).rank = 3 :=
  Matrix.mulVec_surjective_iff_rank_eq_card.mp
    (stoich_surjective_of_det_ne_zero reaction rate u hdet)

/-- A nonzero normal with nonnegative dot product on every reaction column
excludes nondegenerate positive steady states. This covers the all-zero
dot-product case through the full row rank forced by the physical Jacobian. -/
theorem no_nondeg_pos_ss_of_separator (reaction : ι → StdReaction) {rate : ι → ℝ}
    (hκ : ∀ a, 0 < rate a) (normal : Species → ℝ) (hnormal : normal ≠ 0)
    (hsep : ∀ a, 0 ≤ (normal ᵥ* stoichMatrix reaction) a) (u : State) :
    ¬ IsNondegeneratePosSS (liftRates reaction rate) u := by
  rintro ⟨hpos, hss, hdet⟩
  obtain ⟨w, hw, hker⟩ := stoich_positive_kernel_of_steady_state reaction hκ hpos hss
  have hdot : (normal ᵥ* stoichMatrix reaction) ⬝ᵥ w = 0 := by
    rw [← Matrix.dotProduct_mulVec, hker, dotProduct_zero]
  have hzero : normal ᵥ* stoichMatrix reaction = 0 := by
    funext a
    change (normal ᵥ* stoichMatrix reaction) a = 0
    have hprod := (Finset.sum_eq_zero_iff_of_nonneg
      (fun a _ => mul_nonneg (hsep a) (hw a).le)).mp hdot a (Finset.mem_univ a)
    exact (mul_eq_zero.mp hprod).resolve_right (hw a).ne'
  obtain ⟨v, hv⟩ := stoich_surjective_of_det_ne_zero reaction rate u hdet normal
  apply hnormal
  apply dotProduct_self_eq_zero.mp
  calc
    normal ⬝ᵥ normal = normal ⬝ᵥ (stoichMatrix reaction *ᵥ v) := by rw [hv]
    _ = (normal ᵥ* stoichMatrix reaction) ⬝ᵥ v := Matrix.dotProduct_mulVec _ _ _
    _ = 0 := by rw [hzero, zero_dotProduct]

end ZeroOneCRNT
