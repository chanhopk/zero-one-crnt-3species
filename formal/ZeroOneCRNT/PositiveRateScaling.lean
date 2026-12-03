module

public import ZeroOneCRNT.Reduction

set_option linter.style.header false

/-!
# Positive rate scaling for mass-action fields

The coordinate map multiplies each concentration by its positive scale. The
field is divided uniformly by a positive scalar. This gives an exact
correspondence of positive steady states on any finite reaction list.
-/

@[expose] public section

namespace ZeroOneCRNT.PositiveRateScaling

open scoped BigOperators

/-- Scale each rate by its source monomial at the concentration scale,
divided by the common field divisor. -/
noncomputable def scaleRates {ι : Type*} (ρ : ι → StdReaction) (κ : ι → ℝ)
    (S : State) (σ : ℝ) (i : ι) : ℝ :=
  κ i * monomial (ρ i).val.1 S / σ

private theorem monomial_scaleState (s : Reactant) (S v : State) :
    monomial s (scaleState S v) = monomial s S * monomial s v := by
  simp only [monomial_eq_mass_action, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have hc : coord (scaleState S v) i = coord S i * coord v i := by
    fin_cases i <;> rfl
  by_cases h : present (reactantComplex s) i
  · simp [h, hc]
  · simp [h]

theorem scaleRates_pos {ι : Type*} (ρ : ι → StdReaction) {κ : ι → ℝ}
    {S : State} {σ : ℝ} (hS : Positive S) (hσ : 0 < σ) {i : ι} (hi : 0 < κ i) :
    0 < scaleRates ρ κ S σ i := by
  unfold scaleRates
  rw [monomial_eq_mass_action]
  refine div_pos (mul_pos hi (Finset.prod_pos (fun j _ => ?_))) hσ
  split
  · exact (positive_iff_coord _).mp hS j
  · exact zero_lt_one

theorem scaled_f {ι : Type*} [Fintype ι] (ρ : ι → StdReaction) (κ : ι → ℝ)
    (S : State) (σ : ℝ) (v : State) :
    f (liftRates ρ (scaleRates ρ κ S σ)) v =
      normalizeState (σ, σ, σ) (f (liftRates ρ κ) (scaleState S v)) := by
  apply state_ext
  intro i
  have hc (w : State) : coord (normalizeState (σ, σ, σ) w) i = coord w i / σ := by
    fin_cases i <;> rfl
  rw [hc]
  simp only [f, coord_fromCoords, mul_assoc, sum_liftRates, scaleRates, div_eq_mul_inv,
    Finset.sum_mul, monomial_scaleState]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem scaled_f_eq_zero_iff {ι : Type*} [Fintype ι] (ρ : ι → StdReaction) (κ : ι → ℝ)
    (S : State) {σ : ℝ} (hσ : 0 < σ) (v : State) :
    f (liftRates ρ (scaleRates ρ κ S σ)) v = (0, 0, 0) ↔
      f (liftRates ρ κ) (scaleState S v) = (0, 0, 0) := by
  rw [scaled_f]
  rcases f (liftRates ρ κ) (scaleState S v) with ⟨x, y, z⟩
  simp [normalizeState, div_eq_zero_iff, hσ.ne']

/-- Multiply by the concentration scales to map the rescaled positive steady
states to the physical ones. Coordinatewise division is the inverse. -/
noncomputable def steadyStateEquiv {ι : Type*} [Fintype ι] (ρ : ι → StdReaction)
    (κ : ι → ℝ) {S : State} {σ : ℝ} (hS : Positive S) (hσ : 0 < σ) :
    {v : State // Positive v ∧ f (liftRates ρ (scaleRates ρ κ S σ)) v = (0, 0, 0)} ≃
    {u : State // Positive u ∧ f (liftRates ρ κ) u = (0, 0, 0)} where
  toFun v :=
    ⟨scaleState S v, ((diagonalScaling S hS).symm ⟨v, v.property.1⟩).property,
      (scaled_f_eq_zero_iff ρ κ S hσ v).mp v.property.2⟩
  invFun u :=
    ⟨normalizeState S u, (diagonalScaling S hS ⟨u, u.property.1⟩).property,
      (scaled_f_eq_zero_iff ρ κ S hσ _).mpr (by
        rw [scale_normalize S _ hS]
        exact u.property.2)⟩
  left_inv v := Subtype.ext (normalize_scale S _ hS)
  right_inv u := Subtype.ext (scale_normalize S _ hS)

end ZeroOneCRNT.PositiveRateScaling
