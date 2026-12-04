module

public import ZeroOneCRNT.StabilityCeilingDynamics
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

set_option linter.style.header false

/-! The linear shear from the physical graph coordinates to center normal form. -/

@[expose] public section

namespace ZeroOneCRNT.StabilityCeilingCenter

open StabilityCeilingDynamics
open scoped Matrix

def rowFunctional (b : Transverse) : Transverse →L[ℝ] ℝ :=
  b 0 • ContinuousLinearMap.proj 0 + b 1 • ContinuousLinearMap.proj 1

theorem rowFunctional_apply (b u : Transverse) : rowFunctional b u = b ⬝ᵥ u := by
  simp [rowFunctional, dotProduct, Fin.sum_univ_two, smul_eq_mul]

def shear (q : Transverse →L[ℝ] ℝ) : CenterState →L[ℝ] CenterState :=
  let snd := ContinuousLinearMap.snd ℝ ℝ Transverse
  (ContinuousLinearMap.fst ℝ ℝ Transverse - q.comp snd).prod snd

theorem shear_apply (q : Transverse →L[ℝ] ℝ) (u : CenterState) :
    shear q u = (u.1 - q u.2, u.2) := by rfl

def shearEquiv (q : Transverse →L[ℝ] ℝ) : CenterState ≃L[ℝ] CenterState where
  toLinearEquiv :=
    { (shear q).toLinearMap with
      invFun := shear (-q)
      left_inv := by intro x; simp [shear_apply]
      right_inv := by intro x; simp [shear_apply] }
  continuous_toFun := (shear q).continuous
  continuous_invFun := (shear (-q)).continuous

theorem shearEquiv_apply (q : Transverse →L[ℝ] ℝ) (u : CenterState) :
    shearEquiv q u = (u.1 - q u.2, u.2) := rfl

theorem shearEquiv_symm_apply (q : Transverse →L[ℝ] ℝ) (u : CenterState) :
    (shearEquiv q).symm u = (u.1 + q u.2, u.2) := by
  change shear (-q) u = _
  simp [shear_apply, sub_neg_eq_add]

/-- The physical-coordinate differential `(b·u, M u)` conjugates to the
block-diagonal differential `(0, M u)` when the transverse block is invertible.
Only the center coordinate is changed, and the physical time is the same. -/
theorem exists_block_diagonal_center_field (F : CenterState → CenterState)
    (M : Matrix (Fin 2) (Fin 2) ℝ) (b : Transverse) {n : ℕ}
    (hn : 1 ≤ n) (hf : ContDiffAt ℝ n F 0) (hf₀ : F 0 = 0)
    (hjac : ∀ u, fderiv ℝ F 0 u = (b ⬝ᵥ u.2, M *ᵥ u.2)) (hdet : M.det ≠ 0)
    (hspec : ∀ w : ℂ, M.charpoly.eval₂ _root_.Complex.ofRealHom w = 0 → w.re < 0) :
    ∃ q : Transverse →L[ℝ] ℝ,
      let S := shearEquiv q
      let G : CenterState → CenterState := fun u => S (F (S.symm u))
      ContDiffAt ℝ n G 0 ∧ CenterLinearPart G M := by
  let q := rowFunctional (b ᵥ* M⁻¹)
  let S := shearEquiv q
  let G : CenterState → CenterState := fun u => S (F (S.symm u))
  have hq (u : Transverse) : q (M *ᵥ u) = b ⬝ᵥ u := by
    rw [show q (M *ᵥ u) = (b ᵥ* M⁻¹) ⬝ᵥ (M *ᵥ u) from rowFunctional_apply _ _,
      Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdet),
      Matrix.vecMul_one]
  have hsinv : S.symm 0 = 0 := S.symm.map_zero
  have hfs : ContDiffAt ℝ n (fun u => F (S.symm u)) 0 := by
    have hc := S.symm.toContinuousLinearMap.contDiff.contDiffAt (x := (0 : CenterState)) (n := n)
    exact (hsinv.symm ▸ hf).comp 0 hc
  have hG : ContDiffAt ℝ n G 0 := S.toContinuousLinearMap.contDiff.contDiffAt.comp 0 hfs
  have hFd := (hf.differentiableAt (by exact_mod_cast (by omega : n ≠ 0))).hasFDerivAt
  have hin : HasFDerivAt (fun u => F (S.symm u))
      ((fderiv ℝ F 0).comp S.symm.toContinuousLinearMap) 0 := by
    have hh : HasFDerivAt F (fderiv ℝ F 0) (S.symm 0) := hsinv.symm ▸ hFd
    exact hh.comp 0 S.symm.toContinuousLinearMap.hasFDerivAt
  have hout : HasFDerivAt G
      (S.toContinuousLinearMap.comp ((fderiv ℝ F 0).comp S.symm.toContinuousLinearMap)) 0 :=
    S.toContinuousLinearMap.hasFDerivAt.comp 0 hin
  refine ⟨q, hG, ⟨?_, ?_, hspec⟩⟩
  · change S (F (S.symm 0)) = 0
    rw [hsinv, hf₀, map_zero]
  · intro u
    rw [hout.fderiv]
    change S (fderiv ℝ F 0 (S.symm u)) = _
    rw [hjac]
    simp [S, shearEquiv_apply, shearEquiv_symm_apply, hq]

end ZeroOneCRNT.StabilityCeilingCenter
