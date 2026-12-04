module

public import ZeroOneCRNT.StabilityCeilingGraph
public import ZeroOneCRNT.StabilityCeilingDynamics

set_option linter.style.header false

/-! The physical determinant along a positive analytic steady-state graph. -/

@[expose] public section

namespace ZeroOneCRNT.StabilityCeilingResidual

open StabilityCeilingGraph StabilityCeilingDynamics LowMixed Filter
open scoped Matrix Topology

noncomputable def residual {p : Coeff21} (g : PositiveGraph p) (z : ℝ) : ℝ :=
  coord (f21 p (g.x z, g.y z, z)) 2

/-- The derivative reads in the matrix columns used by the physical field. -/
private theorem fderiv_physicalField_apply (p : Coeff21) (u v : Vec) :
    fderiv ℝ (physicalField p) u v = J21 p (fromCoords u) *ᵥ v := by
  have hv : v = ∑ j : Species, v j • (Pi.single j 1 : Vec) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply, smul_eq_mul]
  ext i
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  change (∑ j : Species, v j * jac (physicalField p) u i j) = _
  rw [physicalField_jac, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- Differentiating the three rows along the graph gives the residual slope
in the last entry and zero in the other two entries. -/
theorem jacobian_mul_graph_tangent {p : Coeff21} (g : PositiveGraph p)
    {z : ℝ} (hz : z ∈ g.domain) :
    J21 p (g.x z, g.y z, z) *ᵥ ![deriv g.x z, deriv g.y z, 1] =
      ![0, 0, deriv (residual g) z] := by
  let γ : ℝ → Vec := fun t => coord (g.x t, g.y t, t)
  let v : Vec := ![deriv g.x z, deriv g.y z, 1]
  let J := J21 p (g.x z, g.y z, z)
  have hg : HasDerivAt γ v z := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact (g.x_analytic z hz).differentiableAt.hasDerivAt
    · exact (g.y_analytic z hz).differentiableAt.hasDerivAt
    · exact hasDerivAt_id z
  have hf := (physicalField_smooth p).differentiable (by simp) (γ z)
  have hcomp := hf.hasFDerivAt.comp_hasDerivAt z hg
  rw [fderiv_physicalField_apply, show fromCoords (γ z) = (g.x z, g.y z, z) from rfl] at hcomp
  have hzero : ∀ᶠ t in 𝓝 z, (physicalField p (γ t) 0 = 0 ∧ physicalField p (γ t) 1 = 0) := by
    filter_upwards [g.domain_open.mem_nhds hz] with t ht
    have ht' := (g.positive_pair_iff t (g.x t) (g.y t)).mpr ⟨ht, rfl, rfl⟩
    exact ⟨ht'.2.2.2.1, ht'.2.2.2.2⟩
  have hdetRow (i : Species) : HasDerivAt (fun t => physicalField p (γ t) i) ((J *ᵥ v) i) z :=
    hasDerivAt_pi.mp hcomp i
  have hd0 : (J *ᵥ v) 0 = 0 := (hdetRow 0).unique
    ((hasDerivAt_const z 0).congr_of_eventuallyEq (hzero.mono fun _ ht => ht.1))
  have hd1 : (J *ᵥ v) 1 = 0 := (hdetRow 1).unique
    ((hasDerivAt_const z 0).congr_of_eventuallyEq (hzero.mono fun _ ht => ht.2))
  have hd2 : deriv (residual g) z = (J *ᵥ v) 2 := (hdetRow 2).deriv
  funext i
  fin_cases i
  · exact hd0
  · exact hd1
  · exact hd2.symm

/-- The physical determinant equals the positive implicit block determinant
times the derivative of the physical third-row residual. -/
theorem detJ21_eq_block_mul_residual_deriv {p : Coeff21} (g : PositiveGraph p)
    {z : ℝ} (hz : z ∈ g.domain) :
    detJ21 p (g.x z, g.y z, z) =
      ((J21 p (g.x z, g.y z, z)).submatrix (Fin.castSucc : Fin 2 → Species) Fin.castSucc).det *
        deriv (residual g) z := by
  let v : Vec := ![deriv g.x z, deriv g.y z, 1]
  let J := J21 p (g.x z, g.y z, z)
  have h := jacobian_mul_graph_tangent g hz
  have hd0 : (J *ᵥ v) 0 = 0 := congrFun h 0
  have hd1 : (J *ᵥ v) 1 = 0 := congrFun h 1
  have hd2 : deriv (residual g) z = (J *ᵥ v) 2 := (congrFun h 2).symm
  have hrow (i : Species) : (J *ᵥ v) i = J i 0 * deriv g.x z + J i 1 * deriv g.y z + J i 2 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, v, add_assoc]
  rw [hrow] at hd0 hd1 hd2
  have h02 : J 0 2 = -(J 0 0 * deriv g.x z + J 0 1 * deriv g.y z) := by linarith only [hd0]
  have h12 : J 1 2 = -(J 1 0 * deriv g.x z + J 1 1 * deriv g.y z) := by linarith only [hd1]
  change J.det = (J.submatrix (Fin.castSucc : Fin 2 → Species) Fin.castSucc).det * _
  have hcast0 : Fin.castSucc (0 : Fin 2) = (0 : Species) := rfl
  have hcast1 : Fin.castSucc (1 : Fin 2) = (1 : Species) := rfl
  rw [Matrix.det_fin_three, Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply, hcast0, hcast1, hd2, h02, h12]
  ring

end ZeroOneCRNT.StabilityCeilingResidual
