module

public import ZeroOneCRNT.StabilityCeilingExceptional
public import ZeroOneCRNT.StabilityCeilingGraphTable
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

set_option linter.style.header false

/-! The two zero-count branches of the joint table. -/

@[expose] public section

namespace ZeroOneCRNT.StabilityCeilingZeroCases

open Filter Set LowMixed StabilityCeilingDynamics StabilityCeilingFlow StabilityCeilingJoint
  StabilityCeilingGraph StabilityCeilingGraphTable StabilityCeilingPhysicalCenter
  StabilityCeilingResidual StabilityCeilingExceptional StabilityCeilingConnectivity
open scoped Topology

private def other₁ (i : Species) : Species := ![1, 0, 0] i
private def other₂ (i : Species) : Species := ![2, 2, 1] i

private theorem vector_row (p : Coeff21) (u : Vec) (i : Species) :
    physicalField p u i = rowEval (row p i) (u i) (u (other₁ i)) (u (other₂ i)) := by
  unfold physicalField
  rw [show fromCoords u = (u 0, u 1, u 2) from rfl, f21_eq_rows]
  fin_cases i <;> rfl

/-- With both row sign groups present, each physical consumption sum is
positive at every positive state. -/
theorem negativeSum_pos_of_both_signs (p : Coeff21) (h : AllRowsBothSigns p)
    {u : State} (hu : Positive u) (i : Species) : 0 < negativeSum p u i := by
  let x := coord u
  have hx := (positive_iff_coord u).mp hu
  have hd := (signed_groups_positive p h i (hx (other₁ i)) (hx (other₂ i))).2
  have he : negativeSum p u i = x i * denominator (row p i) (x (other₁ i)) (x (other₂ i)) := by
    obtain ⟨a, b, c⟩ := u
    fin_cases i <;> simp [negativeSum, groupSum, Fin.sum_univ_succ, consumes, present,
      reactantComplex, monomial, row, rowReactant, coord, other₁, other₂, denominator, x] <;> ring
  rw [he]
  exact mul_pos (hx i) hd

private theorem one_sign_of_missing_group (p : Coeff21) (h : ¬ AllRowsBothSigns p) :
    ∃ (i : Species) (σ : ℝ), σ ≠ 0 ∧ ∀ u ∈ orthant, 0 ≤ σ * physicalField p u i := by
  unfold AllRowsBothSigns at h
  push Not at h
  obtain ⟨i, hi⟩ := h
  have hn (j : Fin 7) : 0 ≤ row p i j := p.nonneg _ _
  by_cases hp : 0 < numerator (row p i) 1 1
  · have hd := hi hp
    simp only [denominator, mul_one] at hd
    have h4 : row p i 4 = 0 := by linarith only [hd, hn 4, hn 5, hn 6]
    have h5 : row p i 5 = 0 := by linarith only [hd, hn 4, hn 5, hn 6]
    have h6 : row p i 6 = 0 := by linarith only [hd, hn 4, hn 5, hn 6]
    refine ⟨i, 1, one_ne_zero, fun u hu => ?_⟩
    rw [vector_row, one_mul]
    simp only [rowEval, denominator, h4, h5, h6, zero_mul, zero_add, mul_zero, sub_zero]
    unfold numerator
    exact add_nonneg (add_nonneg (add_nonneg (hn 0) (mul_nonneg (hn 1) (hu _).le))
      (mul_nonneg (hn 2) (hu _).le)) (mul_nonneg (mul_nonneg (hn 3) (hu _).le) (hu _).le)
  · have hp' := not_lt.mp hp
    simp only [numerator, mul_one] at hp'
    have h0 : row p i 0 = 0 := by linarith only [hp', hn 0, hn 1, hn 2, hn 3]
    have h1 : row p i 1 = 0 := by linarith only [hp', hn 0, hn 1, hn 2, hn 3]
    have h2 : row p i 2 = 0 := by linarith only [hp', hn 0, hn 1, hn 2, hn 3]
    have h3 : row p i 3 = 0 := by linarith only [hp', hn 0, hn 1, hn 2, hn 3]
    refine ⟨i, -1, neg_ne_zero.mpr one_ne_zero, fun u hu => ?_⟩
    rw [vector_row]
    simp only [rowEval, numerator, h0, h1, h2, h3, zero_mul, zero_add, zero_sub, neg_mul,
      one_mul, neg_neg]
    unfold denominator
    exact mul_nonneg (hu _).le
      (add_nonneg (add_nonneg (hn 4) (mul_nonneg (hn 5) (hu _).le)) (mul_nonneg (hn 6) (hu _).le))

private theorem det_zero_at_one_sign_row {p : Coeff21} {i : Species} {σ : ℝ}
    (hσ : σ ≠ 0) (hs : ∀ u ∈ orthant, 0 ≤ σ * physicalField p u i)
    {u : Vec} (hu : u ∈ orthant) (hzero : physicalField p u = 0) :
    detAt (physicalField p) u = 0 := by
  let F := physicalField p
  let f := fun u => σ * F u i
  have h0 : f u = 0 := by simp [f, F, hzero]
  have hlocal : IsLocalMin f u := by
    change ∀ᶠ v in 𝓝 u, f u ≤ f v
    rw [h0]
    exact Filter.Eventually.mono (orthant_open.mem_nhds hu) fun v hv => hs v hv
  have hF := ((physicalField_smooth p).differentiable (by simp) u).hasFDerivAt
  let P : Vec →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hproj := P.hasFDerivAt.comp u hF
  have hf : HasFDerivAt f (σ • (P.comp (fderiv ℝ F u))) u := by
    have hf := hproj.const_smul σ
    change HasFDerivAt (fun v : Vec => σ * F v i) _ u at hf
    exact hf
  have hd := hf.fderiv
  rw [hlocal.fderiv_eq_zero] at hd
  apply Matrix.det_eq_zero_of_row_eq_zero i
  intro j
  have he := congrArg (fun A : Vec →L[ℝ] ℝ => A (Pi.single j 1)) hd
  change (0 : ℝ) = σ * jac F u i j at he
  exact (mul_eq_zero.mp he.symm).resolve_left hσ

private theorem no_attractor_of_one_sign_row (D : DegreeFacts) (L : LocalFlowExistence)
    {p : Coeff21} {i : Species} {σ : ℝ} (hσ : σ ≠ 0)
    (hs : ∀ u ∈ orthant, 0 ≤ σ * physicalField p u i) {u : Vec}
    (hu : u ∈ orthant) :
    ¬ AsymptoticallyStableIn (physicalField p) orthant u := by
  apply not_attractor_of_zero_free_one_sided_shift D L orthant_open
    ((physicalField_smooth p).of_le le_top) (Pi.single i σ) orthant (orthant_open.mem_nhds hu)
  intro ε hε x hx he
  have hz : physicalField p x i + ε * σ = 0 := by
    simpa only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, Pi.zero_apply]
      using congrFun he i
  have hprod : 0 < ε * σ ^ 2 := mul_pos hε (sq_pos_of_ne_zero hσ)
  have hsign := hs x hx
  nlinarith only [hsign, hprod, congrArg (fun a : ℝ => σ * a) hz]

/-- A field missing a production or consumption group has zero regular and
attracting positive equilibrium counts. -/
theorem zero_counts_of_missing_sign_group (D : DegreeFacts) (L : LocalFlowExistence)
    (p : Coeff21) (h : ¬ AllRowsBothSigns p) :
    (regularPositiveEquilibria p).encard = 0 ∧ (positiveAttractors p).encard = 0 := by
  obtain ⟨i, σ, hσ, hs⟩ := one_sign_of_missing_group p h
  constructor <;> rw [Set.encard_eq_zero] <;> apply Set.eq_empty_iff_forall_notMem.mpr
  · intro u hu
    exact hu.2.2 (det_zero_at_one_sign_row hσ hs hu.1 hu.2.1)
  · intro u hu
    exact no_attractor_of_one_sign_row D L hσ hs hu.1 hu

/-- When the residual vanishes on the whole positive graph, the determinant
vanishes at its equilibria and a small upward shift of the last row removes
all local zeros. Both counted sets are empty. -/
theorem zero_counts_of_zero_residual (D : DegreeFacts) (L : LocalFlowExistence)
    {p : Coeff21} (g : PositiveGraph p) (h : EqOn (residual g) 0 g.domain) :
    (regularPositiveEquilibria p).encard = 0 ∧ (positiveAttractors p).encard = 0 := by
  constructor <;> rw [Set.encard_eq_zero] <;> apply Set.eq_empty_iff_forall_notMem.mpr
  · intro u hu
    obtain ⟨hz, _, he⟩ := (graph_equilibrium_iff g u).mp ⟨hu.1, hu.2.1⟩
    have hloc : residual g =ᶠ[𝓝 (u 2)] (fun _ => 0) :=
      Filter.Eventually.mono (g.domain_open.mem_nhds hz) fun _ hv => h hv
    have hd : deriv (residual g) (u 2) = 0 := by rw [hloc.deriv_eq, deriv_const]
    have hd' := detJ21_eq_block_mul_residual_deriv g hz
    rw [hd, mul_zero] at hd'
    have hstate : fromCoords u = (g.x (u 2), g.y (u 2), u 2) := by
      calc
        fromCoords u = fromCoords (graphState g (u 2) 0) := congrArg fromCoords he
        _ = _ := by simp [graphState, fromCoords_coord]
    exact hu.2.2 ((physicalField_detAt p u).trans (hstate.symm ▸ hd'))
  · intro u hu
    apply not_attractor_of_zero_free_one_sided_shift D L orthant_open
      ((physicalField_smooth p).of_le le_top) (Pi.single 2 1) orthant
      (orthant_open.mem_nhds hu.1) _ hu
    intro ε hε x hx hE
    have h0 : physicalField p x 0 = 0 := by
      simpa [Pi.single_apply] using congrFun hE 0
    have h1 : physicalField p x 1 = 0 := by
      simpa [Pi.single_apply] using congrFun hE 1
    have h2 : physicalField p x 2 + ε = 0 := by
      simpa [Pi.single_apply] using congrFun hE 2
    obtain ⟨hz, hX, hY⟩ := (g.positive_pair_iff (x 2) (x 0) (x 1)).mp
      ⟨hx 2, hx 0, hx 1, h0, h1⟩
    have hz0 : residual g (x 2) = 0 := h hz
    unfold physicalField at h2
    change coord (f21 p (x 0, x 1, x 2)) 2 + ε = 0 at h2
    rw [hX, hY] at h2
    change residual g (x 2) + ε = 0 at h2
    rw [hz0, zero_add] at h2
    exact hε.ne' h2

end ZeroOneCRNT.StabilityCeilingZeroCases
