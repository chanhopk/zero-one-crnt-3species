module

public import ZeroOneCRNT.Reduction

set_option linter.style.header false

/-!
# Positive source-rate normalization

For one reaction on each source, scale the concentrations by the ratios of the
empty-source rate to the singleton-source rates, and divide the field by the
empty-source rate. This is the normalization used in manuscript §5.3 and
`EXCLUSION_GUIDE.md`. It gives a bijection of positive steady states and
preserves Jacobian nonsingularity and determinant signs. The Jacobian formula
uses right multiplication by the concentration-scale matrix, so it gives no
general preservation of eigenvalues or dynamical stability.
-/

@[expose] public section

namespace ZeroOneCRNT

open scoped BigOperators

/-- A network with the reaction at each index sourced at that reactant. -/
def IsSourceIndexed (ρ : Reactant → StdReaction) : Prop :=
  ∀ s, (ρ s).val.1 = s

/-- The three concentration scales, in species order A, B, C. -/
noncomputable def sourceRateScale (κ : Reactant → ℝ) : State :=
  (κ 0 / κ 1, κ 0 / κ 2, κ 0 / κ 3)

theorem sourceRateScale_pos {κ : Reactant → ℝ} (hκ : ∀ s, 0 < κ s) :
    Positive (sourceRateScale κ) :=
  ⟨div_pos (hκ 0) (hκ 1), div_pos (hκ 0) (hκ 2), div_pos (hκ 0) (hκ 3)⟩

noncomputable def normalizedSourceRates (κ : Reactant → ℝ) (s : Reactant) : ℝ :=
  κ s * monomial s (sourceRateScale κ) / κ 0

theorem normalizedSourceRates_pos {κ : Reactant → ℝ} (hκ : ∀ s, 0 < κ s) (s : Reactant) :
    0 < normalizedSourceRates κ s := by
  have hs := (positive_iff_coord _).mp (sourceRateScale_pos hκ)
  unfold normalizedSourceRates
  rw [monomial_eq_mass_action]
  refine div_pos (mul_pos (hκ s) (Finset.prod_pos (fun i _ => ?_))) (hκ 0)
  split
  · exact hs i
  · exact zero_lt_one

/-- Lean orders the source indices as ∅, A, B, C, AB, AC, BC. -/
theorem normalizedSourceRates_eq {κ : Reactant → ℝ} (hκ : ∀ s, 0 < κ s) :
    normalizedSourceRates κ =
      ![1, 1, 1, 1, κ 0 * κ 4 / (κ 1 * κ 2), κ 0 * κ 5 / (κ 1 * κ 3),
        κ 0 * κ 6 / (κ 2 * κ 3)] := by
  funext s
  fin_cases s <;> norm_num [normalizedSourceRates, monomial, sourceRateScale] <;>
    first
    | exact (hκ 0).ne'
    | field_simp [(hκ 0).ne', (hκ 1).ne', (hκ 2).ne', (hκ 3).ne']

private theorem sourceRate_monomial_scale (s : Reactant) (d v : State) :
    monomial s (scaleState d v) = monomial s d * monomial s v := by
  fin_cases s <;> simp [monomial, scaleState] <;> ring

private theorem sourceRate_dMonomial_scale (s : Reactant) (d v : State) (j : Species) :
    monomial s d * dMonomial s v j = coord d j * dMonomial s (scaleState d v) j := by
  fin_cases s <;> fin_cases j <;> simp [monomial, dMonomial, coord, scaleState] <;> ring

/-- Divide all three components of the original field at the scaled state by κ₀. -/
theorem sourceRate_normalized_f {ρ : Reactant → StdReaction} (hρ : IsSourceIndexed ρ)
    (κ : Reactant → ℝ) (v : State) :
    f (liftRates ρ (normalizedSourceRates κ)) v =
      normalizeState (κ 0, κ 0, κ 0) (f (liftRates ρ κ) (scaleState (sourceRateScale κ) v)) := by
  apply state_ext
  intro i
  have hc (w : State) : coord (normalizeState (κ 0, κ 0, κ 0) w) i = coord w i / κ 0 := by
    fin_cases i <;> rfl
  rw [hc]
  simp only [f, coord_fromCoords, mul_assoc, sum_liftRates, normalizedSourceRates,
    div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  rw [hρ s, sourceRate_monomial_scale]
  ring

theorem sourceRate_normalized_f_eq_zero_iff {ρ : Reactant → StdReaction}
    (hρ : IsSourceIndexed ρ) {κ : Reactant → ℝ} (hκ₀ : 0 < κ 0) (v : State) :
    f (liftRates ρ (normalizedSourceRates κ)) v = (0, 0, 0) ↔
      f (liftRates ρ κ) (scaleState (sourceRateScale κ) v) = (0, 0, 0) := by
  rw [sourceRate_normalized_f hρ]
  rcases f (liftRates ρ κ) (scaleState (sourceRateScale κ) v) with ⟨x, y, z⟩
  simp [normalizeState, div_eq_zero_iff, hκ₀.ne']

/-- The inverse change of concentrations maps normalized positive steady states
bijectively to the original positive steady states. -/
noncomputable def sourceRateSteadyStateEquiv {ρ : Reactant → StdReaction}
    (hρ : IsSourceIndexed ρ) {κ : Reactant → ℝ} (hκ : ∀ s, 0 < κ s) :
    {v : State // Positive v ∧ f (liftRates ρ (normalizedSourceRates κ)) v = (0, 0, 0)} ≃
    {u : State // Positive u ∧ f (liftRates ρ κ) u = (0, 0, 0)} where
  toFun v :=
    ⟨scaleState (sourceRateScale κ) v,
      ((diagonalScaling _ (sourceRateScale_pos hκ)).symm ⟨v, v.property.1⟩).property,
      (sourceRate_normalized_f_eq_zero_iff hρ (hκ 0) v).mp v.property.2⟩
  invFun u :=
    ⟨normalizeState (sourceRateScale κ) u,
      (diagonalScaling _ (sourceRateScale_pos hκ) ⟨u, u.property.1⟩).property,
      (sourceRate_normalized_f_eq_zero_iff hρ (hκ 0) _).mpr (by
        rw [scale_normalize _ _ (sourceRateScale_pos hκ)]
        exact u.property.2)⟩
  left_inv v := Subtype.ext (normalize_scale _ _ (sourceRateScale_pos hκ))
  right_inv u := Subtype.ext (scale_normalize _ _ (sourceRateScale_pos hκ))

theorem sourceRate_normalized_J_f {ρ : Reactant → StdReaction} (hρ : IsSourceIndexed ρ)
    (κ : Reactant → ℝ) (v : State) :
    J_f (liftRates ρ (normalizedSourceRates κ)) v =
      (κ 0)⁻¹ • (J_f (liftRates ρ κ) (scaleState (sourceRateScale κ) v) *
        Matrix.diagonal (coord (sourceRateScale κ))) := by
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal, J_f, mul_assoc,
    sum_liftRates, normalizedSourceRates, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  rw [hρ s]
  linear_combination (κ s * net (ρ s) i * (κ 0)⁻¹) *
    (sourceRate_dMonomial_scale s (sourceRateScale κ) v j)

/-- Determinant multiplier for the diagonal concentration change and uniform field division. -/
noncomputable def sourceRateDetFactor (κ : Reactant → ℝ) : ℝ :=
  (∏ i : Species, coord (sourceRateScale κ) i) / (κ 0) ^ 3

theorem sourceRateDetFactor_pos {κ : Reactant → ℝ} (hκ : ∀ s, 0 < κ s) :
    0 < sourceRateDetFactor κ :=
  div_pos (Finset.prod_pos fun i _ => (positive_iff_coord _).mp (sourceRateScale_pos hκ) i)
    (pow_pos (hκ 0) 3)

theorem sourceRate_normalized_detJ_f {ρ : Reactant → StdReaction} (hρ : IsSourceIndexed ρ)
    (κ : Reactant → ℝ) (v : State) :
    detJ_f (liftRates ρ (normalizedSourceRates κ)) v =
      sourceRateDetFactor κ * detJ_f (liftRates ρ κ) (scaleState (sourceRateScale κ) v) := by
  rw [detJ_f, sourceRate_normalized_J_f hρ, Matrix.det_smul, Matrix.det_mul, Matrix.det_diagonal]
  simp only [sourceRateDetFactor, detJ_f, Fintype.card_fin, div_eq_mul_inv, inv_pow]
  ring

/-- The Jacobian determinant at scaled coordinates is zero, negative or positive
exactly when the determinant of the original field at the corresponding point is. -/
theorem sourceRate_normalized_detJ_f_sign {ρ : Reactant → StdReaction}
    (hρ : IsSourceIndexed ρ) {κ : Reactant → ℝ} (hκ : ∀ s, 0 < κ s) (v : State) :
    let d := detJ_f (liftRates ρ (normalizedSourceRates κ)) v
    let d₀ := detJ_f (liftRates ρ κ) (scaleState (sourceRateScale κ) v)
    (d = 0 ↔ d₀ = 0) ∧ (d < 0 ↔ d₀ < 0) ∧ (0 < d ↔ 0 < d₀) := by
  dsimp only
  rw [sourceRate_normalized_detJ_f hρ]
  have h := sourceRateDetFactor_pos hκ
  refine ⟨by simp [h.ne'], ?_, mul_pos_iff_of_pos_left h⟩
  rw [mul_neg_iff]
  simp [h, h.not_gt]

end ZeroOneCRNT
