module

public import ZeroOneCRNT.LowMixedDegreeFacts
public import ZeroOneCRNT.WitnessM5
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.ODE.Basic

set_option linter.style.header false

/-! Dynamical predicates, linearization, and center-manifold hypotheses for §7. -/

@[expose] public section

namespace ZeroOneCRNT.StabilityCeilingDynamics

open Filter Set LowMixed
open scoped Topology Matrix

section Trajectories

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A forward solution of the original vector field, with its trajectory
remaining in the given state domain for all nonnegative times. -/
def ForwardSolution (F : E → E) (U : Set E) (x : E) (γ : ℝ → E) : Prop :=
  γ 0 = x ∧ MapsTo γ (Ici 0) U ∧ IsIntegralCurveOn γ (fun _ => F) (Ici 0)

def LyapunovStableIn (F : E → E) (U : Set E) (p : E) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x ∈ Metric.ball p δ, ∃ γ : ℝ → E,
    ForwardSolution F U x γ ∧ MapsTo γ (Ici 0) (Metric.ball p ε)

/-- Local asymptotic stability in an open state domain, for fields with
locally unique trajectories. Stability and attraction refer to physical time. -/
def AsymptoticallyStableIn (F : E → E) (U : Set E) (p : E) : Prop :=
  p ∈ U ∧ F p = 0 ∧ LyapunovStableIn F U p ∧
    ∃ δ > 0, ∀ x ∈ Metric.ball p δ, ∃ γ : ℝ → E,
      ForwardSolution F U x γ ∧ Tendsto γ atTop (𝓝 p)

end Trajectories

def orthant : Set Vec := {u | ∀ i, 0 < u i}

theorem orthant_open : IsOpen orthant := by
  rw [show orthant = ⋂ i : Species, {u : Vec | 0 < u i} from by ext u; simp [orthant]]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)

/-- The coefficient field written on `Vec`, the coordinates used by `DegreeFacts`. -/
noncomputable def physicalField (p : Coeff21) (u : Vec) : Vec := coord (f21 p (fromCoords u))

theorem physicalField_smooth (p : Coeff21) : ContDiff ℝ ⊤ (physicalField p) := by
  apply contDiff_pi.mpr
  intro i
  have he : (fun u => physicalField p u i) =
      (fun u => ∑ r, signed p i r * monomial r (fromCoords u)) := by
    funext u
    rw [physicalField, f21, coord_fromCoords]
  rw [he]
  apply ContDiff.sum
  intro r _
  fin_cases r <;> dsimp [monomial, fromCoords] <;> fun_prop

/-- The derivative used by degree theory is the physical polynomial Jacobian. -/
theorem physicalField_jac (p : Coeff21) (u : Vec) :
    jac (physicalField p) u = J21 p (fromCoords u) := by
  ext i j
  let γ : ℝ → Vec := fun t => u + (t - u j) • Pi.single j 1
  have h0 : γ (u j) = u := by simp [γ]
  have hγ : HasDerivAt γ (Pi.single j 1) (u j) := by
    have h := ((hasDerivAt_id (u j)).sub_const (u j)).smul_const (Pi.single j 1 : Vec)
    simpa [γ] using h.const_add u
  have hdiff := (physicalField_smooth p).differentiable (by simp) u
  have hcomp := HasFDerivAt.comp_hasDerivAt_of_eq (u j) hdiff.hasFDerivAt hγ h0.symm
  have hcompi := hasDerivAt_pi.mp hcomp i
  have hline (t : ℝ) : fromCoords (γ t) = slice (fromCoords u) j t := by
    apply state_ext
    intro k
    simp only [slice, coord_fromCoords, γ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases h : k = j
    · subst k; simp
    · simp [h]
  have hfun : (fun t => physicalField p (γ t) i) =
      fun t => coord (f21 p (slice (fromCoords u) j t)) i := by
    funext t
    rw [physicalField, hline]
  change HasDerivAt (fun t => physicalField p (γ t) i) (jac (physicalField p) u i j) (u j) at hcompi
  rw [hfun] at hcompi
  exact hcompi.unique (by simpa only [coord_fromCoords] using J21_hasDerivAt p (fromCoords u) i j)

theorem physicalField_detAt (p : Coeff21) (u : Vec) :
    detAt (physicalField p) u = detJ21 p (fromCoords u) := by
  rw [detAt, physicalField_jac, detJ21]

/-- Teschl, *Ordinary Differential Equations and Dynamical Systems*, Theorem 6.10.
Exponential stability implies local asymptotic stability. This is the restriction
to real dimension three and globally `C¹` fields on an open state domain. -/
def HurwitzLinearization : Prop :=
  ∀ (F : Vec → Vec) (U : Set Vec) (p : Vec), IsOpen U → ContDiff ℝ 1 F → p ∈ U → F p = 0 →
    (∀ w : ℂ, (jac F p).charpoly.eval₂ _root_.Complex.ofRealHom w = 0 → w.re < 0) →
    AsymptoticallyStableIn F U p

/-- The original field is locally asymptotically stable at a positive
negative-determinant equilibrium, conditional on linearization. -/
theorem attractor_of_det_neg (lin : HurwitzLinearization) (p : Coeff21) (u : State)
    (hu : IsPosSS21 p u) (hdet : detJ21 p u < 0) :
    AsymptoticallyStableIn (physicalField p) orthant (coord u) := by
  have hF := (physicalField_smooth p).of_le (by simp : (1 : WithTop ℕ∞) ≤ ⊤)
  apply lin (physicalField p) orthant (coord u) orthant_open hF
    ((positive_iff_coord u).mp hu.1)
  · rw [physicalField, fromCoords_coord, hu.2]
    funext i
    fin_cases i <;> rfl
  · rw [physicalField_jac, fromCoords_coord]
    exact (det_neg_iff_charpoly_root_re_neg p u hu).mp hdet

abbrev Transverse := Fin 2 → ℝ
abbrev CenterState := ℝ × Transverse

def CenterLinearPart (F : CenterState → CenterState) (M : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  F 0 = 0 ∧ (∀ u, fderiv ℝ F 0 u = (0, M *ᵥ u.2)) ∧
    (∀ w : ℂ, M.charpoly.eval₂ _root_.Complex.ofRealHom w = 0 → w.re < 0)

/-- The invariance equation of a graph over the one-dimensional center axis. -/
def CenterGraph (F : CenterState → CenterState) (n : ℕ) (h : ℝ → Transverse) : Prop :=
  ContDiffAt ℝ n h 0 ∧ h 0 = 0 ∧ HasDerivAt h 0 0 ∧
    ∀ᶠ x in 𝓝 (0 : ℝ), (F (x, h x)).2 = (F (x, h x)).1 • deriv h x

/-- Wiggins, *Ordinary Differential Equations*, §10.1, Theorem 5, in center
dimension one and transverse dimension two, with block diagonal linear part. -/
def CenterManifoldExistence : Prop :=
  ∀ (F : CenterState → CenterState) (M : Matrix (Fin 2) (Fin 2) ℝ) (n : ℕ),
    2 ≤ n → ContDiffAt ℝ n F 0 → CenterLinearPart F M →
    ∃ h, CenterGraph F n h

/-- Wiggins, *Ordinary Differential Equations*, §10.1, Theorem 6(i), the
asymptotic-stability and instability implications with stable transverse part. -/
def CenterManifoldReduction : Prop :=
  ∀ (F : CenterState → CenterState) (M : Matrix (Fin 2) (Fin 2) ℝ)
    (n : ℕ) (h : ℝ → Transverse),
    2 ≤ n → ContDiffAt ℝ n F 0 → CenterLinearPart F M → CenterGraph F n h →
    let reduced : ℝ → ℝ := fun x => (F (x, h x)).1
    (AsymptoticallyStableIn reduced univ 0 → AsymptoticallyStableIn F univ 0) ∧
    (¬ LyapunovStableIn reduced univ 0 → ¬ LyapunovStableIn F univ 0)

/-- For `M h = a v` and `L = M + v b`, multiplication by `det M` turns the
scalar center coefficient `a + b h` into `a det L`. This algebra applies
also to the witness graphs, with `v = φ′(z₀) + e`. -/
theorem center_coefficient_mul_det (L M : Matrix (Fin 2) (Fin 2) ℝ)
    (v b h : Transverse) (a : ℝ) (hL : ∀ i j, L i j = M i j + v i * b j)
    (hh : M *ᵥ h = a • v) : (a + b ⬝ᵥ h) * M.det = a * L.det := by
  have h₀ := congrFun hh 0
  have h₁ := congrFun hh 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at h₀ h₁
  simp only [Matrix.det_fin_two, hL, dotProduct, Fin.sum_univ_two]
  linear_combination (b 0 * M 1 1 - b 1 * M 1 0) * h₀ + (b 1 * M 0 0 - b 0 * M 0 1) * h₁

end ZeroOneCRNT.StabilityCeilingDynamics
