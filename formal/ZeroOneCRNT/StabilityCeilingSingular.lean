module

public import ZeroOneCRNT.StabilityCeilingDynamics
public import Mathlib.Analysis.Calculus.Deriv.Slope

set_option linter.style.header false

/-! Local sign and spectral calculations for a finite-order singular zero. -/

@[expose] public section

namespace ZeroOneCRNT.StabilityCeilingSingular

open Filter Set Polynomial StabilityCeilingDynamics
open scoped Topology

/-- Leading order from the punctured limit of the residual divided by the
corresponding monomial. The variable has already been translated to zero. -/
def LeadingOrder (g : ℝ → ℝ) (m : ℕ) (a : ℝ) : Prop :=
  Tendsto (fun t => g t / t ^ m) (𝓝[≠] (0 : ℝ)) (𝓝 a)

/-- The nonzero leading monomial determines the residual's signs on both sides. -/
theorem leadingOrder_eventually_sign {g : ℝ → ℝ} {m : ℕ} {a : ℝ}
    (ha : a ≠ 0) (h : LeadingOrder g m a) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), (0 < g t ↔ 0 < a * t ^ m) ∧ (g t < 0 ↔ a * t ^ m < 0) := by
  have hn : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ≠ 0 := self_mem_nhdsWithin
  rcases lt_or_gt_of_ne ha with ha | ha
  · have hneg : ∀ᶠ t in 𝓝[≠] (0 : ℝ), g t / t ^ m < 0 := h.eventually (Iio_mem_nhds ha)
    filter_upwards [hn, hneg] with t ht hneg
    have he : g t = (g t / t ^ m) * t ^ m := (div_mul_cancel₀ _ (pow_ne_zero _ ht)).symm
    rw [he]
    simp only [mul_pos_iff, mul_neg_iff, hneg, ha, true_and, not_lt_of_ge hneg.le,
      not_lt_of_ge ha.le, false_and, false_or]
  · have hpos : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < g t / t ^ m := h.eventually (Ioi_mem_nhds ha)
    filter_upwards [hn, hpos] with t ht hpos
    have he : g t = (g t / t ^ m) * t ^ m := (div_mul_cancel₀ _ (pow_ne_zero _ ht)).symm
    rw [he]
    simp only [mul_pos_iff, mul_neg_iff, hpos, ha, true_and, not_lt_of_ge hpos.le,
      not_lt_of_ge ha.le, false_and, or_false]

/-- A singular finite-order sign-changing zero consumes at least three units
of multiplicity. The derivative rules out a linear leading term. -/
theorem three_le_odd_leading_order_of_singular {g : ℝ → ℝ} {m : ℕ} {a : ℝ}
    (h0 : g 0 = 0) (hd : HasDerivAt g 0 0) (ha : a ≠ 0) (h : LeadingOrder g m a)
    (hodd : Odd m) : 3 ≤ m := by
  have hm : m ≠ 1 := by
    rintro rfl
    have hs : Tendsto (fun t => g t / t ^ 1) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have hslope : slope g 0 = fun t => g t / t ^ 1 := by
        funext t
        rw [slope_def_field, h0, sub_zero, sub_zero, pow_one]
      rw [← hslope]
      exact hd.tendsto_slope
    exact ha (tendsto_nhds_unique h hs)
  obtain ⟨k, hk⟩ := hodd
  omega

/-- The leading monomial points toward the zero from both sides exactly for
odd order and a negative coefficient. -/
theorem monomial_points_inward_iff {m : ℕ} {a : ℝ} :
    ((∀ t < 0, 0 < a * t ^ m) ∧ (∀ t > 0, a * t ^ m < 0)) ↔ Odd m ∧ a < 0 := by
  constructor
  · rintro ⟨hleft, hright⟩
    have ha := hright 1 zero_lt_one
    simp only [one_pow, mul_one] at ha
    refine ⟨?_, ha⟩
    rcases Nat.even_or_odd m with he | ho
    · have h := hleft (-1) (by norm_num)
      exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg ha.le (he.pow_nonneg _)) h).elim
    · exact ho
  · rintro ⟨hodd, ha⟩
    exact ⟨fun t ht => mul_pos_of_neg_of_neg ha (hodd.pow_neg ht),
      fun t ht => mul_neg_of_neg_of_pos ha (pow_pos ht _)⟩

def PointsInwardAtZero (g : ℝ → ℝ) : Prop :=
  ∃ r > 0, (∀ t ∈ Ioo (-r) 0, 0 < g t) ∧ (∀ t ∈ Ioo 0 r, g t < 0)

/-- Olver, *Nonlinear Ordinary Differential Equations*, §4, Theorem 4.4.
The scalar phase-line criterion, restricted to fields `C¹` near the equilibrium. -/
def ScalarPhaseLine : Prop :=
  ∀ g : ℝ → ℝ, ContDiffAt ℝ 1 g 0 → g 0 = 0 →
    (AsymptoticallyStableIn g univ 0 ↔ PointsInwardAtZero g)

/-- The standard scalar criterion tests the sign and parity of a finite leading order. -/
theorem scalar_attractor_of_leading_order_iff (phaseLine : ScalarPhaseLine)
    {g : ℝ → ℝ} {m : ℕ} {a : ℝ} (hg : ContDiffAt ℝ 1 g 0)
    (h0 : g 0 = 0) (ha : a ≠ 0) (h : LeadingOrder g m a) :
    AsymptoticallyStableIn g univ 0 ↔ Odd m ∧ a < 0 := by
  have hev := leadingOrder_eventually_sign ha h
  obtain ⟨U, hU, hUS⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hev
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU
  have hsign (t : ℝ) (hball : |t| < r) (hn : t ≠ 0) :
      (0 < g t ↔ 0 < a * t ^ m) ∧ (g t < 0 ↔ a * t ^ m < 0) := by
    have ht : t ∈ Metric.ball 0 r := by simpa [Real.dist_eq] using hball
    exact hUS ⟨hrU ht, hn⟩
  rw [phaseLine g hg h0]
  constructor
  · rintro ⟨d, hd, hleft, hright⟩
    let t := min r d / 2
    have ht : 0 < t := half_pos (lt_min hr hd)
    have htr : t < r := (half_lt_self (lt_min hr hd)).trans_le (min_le_left _ _)
    have htd : t < d := (half_lt_self (lt_min hr hd)).trans_le (min_le_right _ _)
    have hp : a * t ^ m < 0 := (hsign t (by simpa only [abs_of_pos ht] using htr) ht.ne').2.mp
      (hright t ⟨ht, htd⟩)
    have hn : 0 < a * (-t) ^ m :=
      (hsign (-t) (by simpa only [abs_neg, abs_of_pos ht] using htr) (neg_ne_zero.mpr ht.ne')).1.mp
        (hleft (-t) ⟨neg_lt_neg htd, neg_lt_zero.mpr ht⟩)
    have hneg : a < 0 := (mul_neg_iff.mp hp).resolve_left
      (fun h => (not_lt_of_ge (pow_pos ht m).le) h.2) |>.1
    refine ⟨?_, hneg⟩
    rcases Nat.even_or_odd m with he | ho
    · exact ((not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hneg.le (he.pow_nonneg _))) hn).elim
    · exact ho
  · intro hm
    obtain ⟨hleft, hright⟩ := monomial_points_inward_iff.mpr hm
    refine ⟨r, hr, ?_, ?_⟩
    · intro t ht
      have hball : |t| < r := by rw [abs_of_neg ht.2]; linarith only [ht.1]
      exact (hsign t hball ht.2.ne).1.mpr (hleft t ht.2)
    · intro t ht
      have hball : |t| < r := by simpa only [abs_of_pos ht.1] using ht.2
      exact (hsign t hball ht.1.ne').2.mpr (hright t ht.1)

/-- A singular cubic with strictly positive transverse trace and determinant
coefficients has a simple zero root, with both other roots in the left half-plane. -/
theorem simple_zero_stable_nonzero_spectrum (J : Matrix Species Species ℝ)
    (h₁ : 0 < rhA1 J) (h₂ : 0 < rhA2 J) (h₃ : J.det = 0) :
    J.charpoly.rootMultiplicity 0 = 1 ∧ ∀ w : ℂ, w ≠ 0 →
      J.charpoly.eval₂ _root_.Complex.ofRealHom w = 0 → w.re < 0 := by
  let Q : ℝ[X] := X ^ 2 + C (rhA1 J) * X + C (rhA2 J)
  have hQ0 : Q.eval 0 = rhA2 J := by simp [Q]
  have hQr : ¬ Q.IsRoot 0 := by rw [Polynomial.IsRoot, hQ0]; exact h₂.ne'
  have hQne : Q ≠ 0 := fun he => hQr (by simp [he, Polynomial.IsRoot])
  have hpoly : J.charpoly = Q * X := by
    rw [charpoly_routhHurwitz]
    simp only [rhA3, h₃, neg_zero, map_zero, add_zero, Q]
    ring
  constructor
  · rw [hpoly, show (X : ℝ[X]) = (X - C 0) ^ 1 by simp,
      rootMultiplicity_mul_X_sub_C_pow hQne, rootMultiplicity_eq_zero hQr, zero_add]
  · intro w hne hw
    rw [hpoly, eval₂_mul, eval₂_X] at hw
    have hq : w ^ 2 + ((rhA1 J : ℝ) : ℂ) * w + ((rhA2 J : ℝ) : ℂ) = 0 := by
      simpa only [Q, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C,
        _root_.Complex.ofRealHom_eq_coe] using (mul_eq_zero.mp hw).resolve_right hne
    have hre := congrArg _root_.Complex.re hq
    have him := congrArg _root_.Complex.im hq
    simp only [pow_two, _root_.Complex.add_re, _root_.Complex.add_im, _root_.Complex.mul_re,
      _root_.Complex.mul_im, _root_.Complex.ofReal_re, _root_.Complex.ofReal_im,
      _root_.Complex.zero_re, _root_.Complex.zero_im] at hre him
    have hi : w.im * (2 * w.re + rhA1 J) = 0 := by linear_combination him
    by_contra! hn
    have hpos : 0 < 2 * w.re + rhA1 J := by linarith only [hn, h₁]
    have hz := (mul_eq_zero.mp hi).resolve_right hpos.ne'
    rw [hz] at hre
    nlinarith only [hre, mul_nonneg h₁.le hn, sq_nonneg w.re, h₂]

private noncomputable def selectedFlux (p : Coeff21) (u : State) (i j : Species) (b : Bool) : ℝ :=
  ∑ r, if consumes i r = b ∧ consumes j r then p.coeff i r * monomial r u else 0

private theorem selectedFlux_le_groupSum (p : Coeff21) {u : State} (hu : Positive u)
    (i j : Species) (b : Bool) :
    0 ≤ selectedFlux p u i j b ∧ selectedFlux p u i j b ≤ groupSum p u i b := by
  have nonneg_flux (r : Reactant) : 0 ≤ p.coeff i r * monomial r u := by
    apply mul_nonneg (p.nonneg _ _)
    rw [monomial_eq_mass_action]
    exact Finset.prod_nonneg fun j _ => by
      split
      · exact ((positive_iff_coord u).mp hu j).le
      · exact zero_le_one
  constructor
  · exact Finset.sum_nonneg fun r _ => by split <;> simp [nonneg_flux]
  · exact Finset.sum_le_sum fun r _ => by
      split
      next h => rw [ite_eq_left h.1]
      next => split <;> first | exact nonneg_flux r | exact le_rfl

private theorem jacobian_mul_coord_eq_flux (p : Coeff21) (u : State) (i j : Species) :
    J21 p u i j * coord u j = selectedFlux p u i j false - selectedFlux p u i j true := by
  have hderiv (r : Reactant) : dMonomial r u j * coord u j =
      if consumes j r then monomial r u else 0 := by
    fin_cases r <;> fin_cases j <;>
      simp [dMonomial, coord, consumes, present, reactantComplex, monomial, mul_comm]
  simp only [J21, Finset.sum_mul, selectedFlux, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro r _
  rw [mul_assoc, hderiv]
  cases hi : consumes i r <;> cases consumes j r <;> simp [signed, hi]

private theorem jacobian_diagonal_eq_neg_flux (p : Coeff21) (u : State) (i : Species) :
    J21 p u i i * coord u i = -negativeSum p u i := by
  rw [jacobian_mul_coord_eq_flux]
  simp [selectedFlux, negativeSum, groupSum]

/-- At a positive equilibrium the off-diagonal derivatives in concentration
coordinates are bounded by the balanced consumption flux. -/
theorem scaled_jacobian_entry_abs_le (p : Coeff21) {u : State} (hu : IsPosSS21 p u)
    (i j : Species) : |J21 p u i j * coord u j| ≤ negativeSum p u i := by
  have hbal : positiveSum p u i = negativeSum p u i := by
    apply sub_eq_zero.mp
    rw [← coord_f21_eq_sums, hu.2]
    fin_cases i <;> rfl
  obtain ⟨hplus₀, hplus⟩ := selectedFlux_le_groupSum p hu.1 i j false
  obtain ⟨hminus₀, hminus⟩ := selectedFlux_le_groupSum p hu.1 i j true
  change selectedFlux p u i j false ≤ positiveSum p u i at hplus
  change selectedFlux p u i j true ≤ negativeSum p u i at hminus
  rw [hbal] at hplus
  rw [jacobian_mul_coord_eq_flux, abs_le]
  exact ⟨by linarith only [hplus₀, hminus], by linarith only [hplus, hminus₀]⟩

theorem principal_minor_nonneg (p : Coeff21) {u : State} (hu : IsPosSS21 p u)
    (i j : Species) : 0 ≤ J21 p u i i * J21 p u j j - J21 p u i j * J21 p u j i := by
  have habs := mul_le_mul (scaled_jacobian_entry_abs_le p hu i j)
    (scaled_jacobian_entry_abs_le p hu j i) (abs_nonneg _) ((abs_nonneg _).trans
      (scaled_jacobian_entry_abs_le p hu i j))
  have hbound := (le_abs_self ((J21 p u i j * coord u j) * (J21 p u j i * coord u i))).trans
    (by simpa only [abs_mul] using habs)
  have hdiag (k : Species) : negativeSum p u k = -(J21 p u k k * coord u k) := by
    rw [jacobian_diagonal_eq_neg_flux, neg_neg]
  rw [hdiag i, hdiag j] at hbound
  have hscaled : 0 ≤ (coord u i * coord u j) *
      (J21 p u i i * J21 p u j j - J21 p u i j * J21 p u j i) := by nlinarith only [hbound]
  by_contra! hn
  have hpositive := (positive_iff_coord u).mp hu.1
  exact (not_lt_of_ge hscaled) (mul_neg_of_pos_of_neg (mul_pos (hpositive i) (hpositive j)) hn)

/-- The spectrum conclusion applies to the ordinary singular positive graph
when the consumed groups are present and the leading implicit block is positive. -/
theorem singular_pos_block_spectrum (p : Coeff21) {u : State} (hu : IsPosSS21 p u)
    (hloss : ∀ i, 0 < negativeSum p u i) (hdet : detJ21 p u = 0)
    (hblock : 0 < ((J21 p u).submatrix (Fin.castSucc : Fin 2 → Species) Fin.castSucc).det) :
    (J21 p u).charpoly.rootMultiplicity 0 = 1 ∧ ∀ w : ℂ, w ≠ 0 →
      (J21 p u).charpoly.eval₂ _root_.Complex.ofRealHom w = 0 → w.re < 0 := by
  apply simple_zero_stable_nonzero_spectrum _ _ _ hdet
  · have hdiag (i : Species) : J21 p u i i < 0 := by
      by_contra! hn
      have hm := mul_nonneg hn ((positive_iff_coord u).mp hu.1 i).le
      rw [jacobian_diagonal_eq_neg_flux] at hm
      exact (not_lt_of_ge hm) (neg_lt_zero.mpr (hloss i))
    simp only [rhA1, Matrix.trace, Fin.sum_univ_three, Matrix.diag_apply]
    linarith only [hdiag 0, hdiag 1, hdiag 2]
  · have cast0 : (0 : Fin 2).castSucc = (0 : Species) := rfl
    have cast1 : (1 : Fin 2).castSucc = (1 : Species) := rfl
    simp only [Matrix.det_fin_two, Matrix.submatrix_apply, cast0, cast1] at hblock
    exact add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg hblock (principal_minor_nonneg p hu 0 2))
      (principal_minor_nonneg p hu 1 2)

end ZeroOneCRNT.StabilityCeilingSingular
