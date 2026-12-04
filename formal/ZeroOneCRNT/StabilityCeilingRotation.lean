module

public import ZeroOneCRNT.StabilityCeilingConnectivity
public import ZeroOneCRNT.StabilityCeilingLowMixed
public import ZeroOneCRNT.StabilityCeilingJoint

set_option linter.style.header false

/-! Species rotations preserve the counted sets of the joint table. -/

@[expose] public section

namespace ZeroOneCRNT.StabilityCeilingRotation

open Set LowMixed StabilityCeilingDynamics StabilityCeilingConnectivity
  StabilityCeilingLowMixed StabilityCeilingJoint

/-- The cyclic rotation of the vector coordinates. -/
abbrev rotateVec := reindex rotateSpecies.symm

private abbrev T := rotateVec

/-- Both the states and the field values undergo the same coordinate rotation. -/
theorem rotate_physicalField (p : Coeff21) (u : Vec) :
    physicalField (rotate p) (rotateVec u) = rotateVec (physicalField p u) := by
  have he : fromCoords (T u) = relabelState rotateSpecies.symm (fromCoords u) := by
    apply state_ext
    intro i
    simp [T, reindex_apply, coord_fromCoords]
  unfold physicalField
  rw [he, rotate_f21]
  funext i
  simp [reindex_apply]

/-- The coordinate rotation conjugates the physical Jacobian and preserves its determinant. -/
theorem rotate_detAt (p : Coeff21) (u : Vec) :
    detAt (physicalField (rotate p)) (rotateVec u) = detAt (physicalField p) u := by
  let P : Vec →L[ℝ] Vec :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (rotateSpecies i)
  have hp (v : Vec) : P v = T v := rfl
  let F := physicalField p
  let G := physicalField (rotate p)
  have he : G ∘ P = P ∘ F := funext fun v => by
    simpa only [Function.comp_apply, hp] using rotate_physicalField p v
  have hF := ((physicalField_smooth p).differentiable (by simp) u).hasFDerivAt
  have hG := ((physicalField_smooth (rotate p)).differentiable (by simp) (P u)).hasFDerivAt
  have h := hG.comp u P.hasFDerivAt
  rw [he] at h
  have hd := h.unique (P.hasFDerivAt.comp u hF)
  have hj (j : Species) : P (Pi.single (rotateSpecies j) 1 : Vec) = Pi.single j 1 := by
    funext i
    change (Pi.single (rotateSpecies j) 1 : Vec) (rotateSpecies i) = (Pi.single j 1 : Vec) i
    simp [Pi.single_apply]
  have hJ : jac G (T u) = (jac F u).submatrix rotateSpecies rotateSpecies := by
    ext i j
    have hcol := congrArg (fun A : Vec →L[ℝ] Vec => A (Pi.single (rotateSpecies j) 1) i) hd
    change fderiv ℝ G (P u) (P (Pi.single (rotateSpecies j) 1)) i =
      fderiv ℝ F u (Pi.single (rotateSpecies j) 1) (rotateSpecies i) at hcol
    rwa [hj, hp] at hcol
  change (jac G (T u)).det = (jac F u).det
  rw [hJ, Matrix.det_submatrix_equiv_self]

private theorem attractor_iff_rotate (p : Coeff21) (u : Vec) :
    u ∈ positiveAttractors p ↔ T u ∈ positiveAttractors (rotate p) := by
  constructor
  · exact stable_reindex _ (rotate_physicalField p)
  · intro h
    let U := reindex rotateSpecies
    have hU (x : Vec) : U (T x) = x := by
      funext i
      simp [U, T, reindex_apply]
    have hT (x : Vec) : T (U x) = x := by
      funext i
      simp [U, T, reindex_apply]
    have he (v : Vec) : physicalField p (U v) = U (physicalField (rotate p) v) := by
      have hv := congrArg U (rotate_physicalField p (U v))
      rwa [hT, hU, eq_comm] at hv
    have hs := stable_reindex rotateSpecies he h
    change AsymptoticallyStableIn (physicalField p) orthant (U (T u)) at hs
    rwa [hU] at hs

private theorem equilibrium_iff_rotate (p : Coeff21) (u : Vec) :
    (u ∈ orthant ∧ physicalField p u = 0) ↔
      (T u ∈ orthant ∧ physicalField (rotate p) (T u) = 0) := by
  have hp : u ∈ orthant ↔ T u ∈ orthant := by
    constructor
    · exact fun h i => h (rotateSpecies i)
    · intro h i
      have hi := h (rotateSpecies.symm i)
      change 0 < u (rotateSpecies (rotateSpecies.symm i)) at hi
      rwa [Equiv.apply_symm_apply] at hi
  rw [rotate_physicalField, ← hp]
  change (u ∈ orthant ∧ physicalField p u = 0) ↔
    (u ∈ orthant ∧ rotateVec (physicalField p u) = rotateVec 0)
  rw [rotateVec.injective.eq_iff]

private theorem regular_iff_rotate (p : Coeff21) (u : Vec) :
    u ∈ regularPositiveEquilibria p ↔ T u ∈ regularPositiveEquilibria (rotate p) := by
  change (u ∈ orthant ∧ physicalField p u = 0 ∧ detAt (physicalField p) u ≠ 0) ↔
    (T u ∈ orthant ∧ physicalField (rotate p) (T u) = 0 ∧
      detAt (physicalField (rotate p)) (T u) ≠ 0)
  rw [← and_assoc, ← and_assoc, ← equilibrium_iff_rotate, rotate_detAt]

/-- The two physical cardinalities and the all-regular property are
invariant under the cyclic species rotation. -/
theorem rotate_preserves_joint_counts (p : Coeff21) :
    (regularPositiveEquilibria (rotate p)).encard = (regularPositiveEquilibria p).encard ∧
      (positiveAttractors (rotate p)).encard = (positiveAttractors p).encard ∧
      (AllRegular (rotate p) ↔ AllRegular p) := by
  refine ⟨(Set.encard_congr (T.toEquiv.subtypeEquiv (regular_iff_rotate p))).symm,
    (Set.encard_congr (T.toEquiv.subtypeEquiv (attractor_iff_rotate p))).symm, ?_⟩
  constructor
  · intro h u hpos hzero
    obtain ⟨hp, hz⟩ := (equilibrium_iff_rotate p u).mp ⟨hpos, hzero⟩
    simpa only [rotate_detAt] using h _ hp hz
  · intro h u hpos hzero
    obtain ⟨v, rfl⟩ := T.surjective u
    obtain ⟨hp, hz⟩ := (equilibrium_iff_rotate p v).mpr ⟨hpos, hzero⟩
    simpa only [rotate_detAt] using h _ hp hz

end ZeroOneCRNT.StabilityCeilingRotation
