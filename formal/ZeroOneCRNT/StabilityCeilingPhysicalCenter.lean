module

public import ZeroOneCRNT.StabilityCeilingMultiplicity
public import ZeroOneCRNT.StabilityCeilingCenter
public import ZeroOneCRNT.StabilityCeilingCenterTransfer
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

set_option linter.style.header false

/-! The physical coordinate change used at a singular graph equilibrium. -/

@[expose] public section

namespace ZeroOneCRNT.StabilityCeilingPhysicalCenter

open Filter Set Polynomial LowMixed StabilityCeilingDynamics StabilityCeilingGraph
  StabilityCeilingResidual StabilityCeilingMultiplicity StabilityCeilingSingular
  StabilityCeilingCenter StabilityCeilingCenterTransfer
open scoped Topology Matrix

/-- Translate the free coordinate to a graph zero and subtract the graph
from the two implicit coordinates. -/
def graphCoordinates {p : Coeff21} (g : PositiveGraph p) (z₀ : ℝ) (x : Vec) : CenterState :=
  (x 2 - z₀, ![x 0 - g.x (x 2), x 1 - g.y (x 2)])

/-- Recover physical concentrations from the translated graph coordinates. -/
def graphState {p : Coeff21} (g : PositiveGraph p) (z₀ : ℝ) (w : CenterState) : Vec :=
  let z := z₀ + w.1
  coord (g.x z + w.2 0, g.y z + w.2 1, z)

theorem graphCoordinates_graphState {p : Coeff21} (g : PositiveGraph p) (z₀ : ℝ)
    (w : CenterState) : graphCoordinates g z₀ (graphState g z₀ w) = w := by
  rcases w with ⟨s, u⟩
  refine Prod.ext (add_sub_cancel_left _ _) ?_
  funext i
  fin_cases i <;> simp [graphCoordinates, graphState, coord]

theorem graphState_graphCoordinates {p : Coeff21} (g : PositiveGraph p) (z₀ : ℝ) (x : Vec) :
    graphState g z₀ (graphCoordinates g z₀ x) = x := by
  funext i
  fin_cases i <;> simp [graphCoordinates, graphState, coord]

/-- Derivatives of the two implicit concentrations with respect to the free concentration. -/
noncomputable def tangent {p : Coeff21} (g : PositiveGraph p) (z : ℝ) : Transverse :=
  ![deriv g.x z, deriv g.y z]

/-- The two coefficients in the difference of a physical row from its value on the graph. -/
noncomputable def rowTangent {p : Coeff21} (g : PositiveGraph p) (z₀ : ℝ)
    (w : CenterState) (i : Species) (j : Fin 2) : ℝ :=
  let z := z₀ + w.1
  let a := fun k => ((projectedMatrix p 2) i k).eval z
  ![a 1 + a 3 * (g.y z + w.2 1), a 2 + a 3 * g.x z] j

private theorem graph_field_difference {p : Coeff21} (g : PositiveGraph p) (z₀ : ℝ)
    (w : CenterState) (i : Species) :
    physicalField p (graphState g z₀ w) i -
        physicalField p (graphState g z₀ (w.1, 0)) i =
      rowTangent g z₀ w i ⬝ᵥ w.2 := by
  rcases w with ⟨s, u⟩
  let z := z₀ + s
  let x := g.x z
  let y := g.y z
  let V := (projectedMatrix p 2).map (Polynomial.eval z)
  have h₁ := congrFun (projectedMatrix_mulVec p 2 (x + u 0, y + u 1, z)) i
  have h₂ := congrFun (projectedMatrix_mulVec p 2 (x, y, z)) i
  simp only [physicalField, graphState, fromCoords_coord, Pi.zero_apply, add_zero]
  change coord (f21 p (x + u 0, y + u 1, z)) i -
    coord (f21 p (x, y, z)) i = ((![
      V i 1 + V i 3 * (y + u 1), V i 2 + V i 3 * x] : Transverse) ⬝ᵥ u)
  rw [← h₁, ← h₂]
  simp [V, projectedLift, coord, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  ring

/-- The original field expressed in graph coordinates, with the same time. -/
noncomputable def graphField {p : Coeff21} (g : PositiveGraph p) (z₀ : ℝ)
    (w : CenterState) : CenterState :=
  let f := physicalField p (graphState g z₀ w)
  (f 2, (fun i : Fin 2 => f i.castSucc) - f 2 • tangent g (z₀ + w.1))

/-- The first two rows vanish on the graph, giving an exact transverse
factorization and the original residual in the last physical row. -/
theorem graphField_formula {p : Coeff21} (g : PositiveGraph p) (z₀ : ℝ)
    (w : CenterState) (hz : z₀ + w.1 ∈ g.domain) :
    let A := fun (i : Fin 2) j => rowTangent g z₀ w i.castSucc j
    let b := rowTangent g z₀ w 2
    let z := z₀ + w.1
    let dz := residual g z + b ⬝ᵥ w.2
    graphField g z₀ w = (dz, A *ᵥ w.2 - dz • tangent g z) := by
  dsimp only
  let z := z₀ + w.1
  have hpair := (g.positive_pair_iff z (g.x z) (g.y z)).mpr ⟨hz, rfl, rfl⟩
  have hr (i : Species) : physicalField p (graphState g z₀ w) i =
      physicalField p (graphState g z₀ (w.1, 0)) i + rowTangent g z₀ w i ⬝ᵥ w.2 := by
    linarith only [graph_field_difference g z₀ w i]
  have hbase (i : Species) : physicalField p (graphState g z₀ (w.1, 0)) i =
      coord (f21 p (g.x z, g.y z, z)) i := by
    simp [physicalField, graphState, fromCoords_coord, z]
  have hf₂ : physicalField p (graphState g z₀ w) 2 =
      residual g z + rowTangent g z₀ w 2 ⬝ᵥ w.2 := by
    rw [hr, hbase]
    rfl
  refine Prod.ext hf₂ ?_
  change (fun i : Fin 2 => physicalField p (graphState g z₀ w) i.castSucc) -
      physicalField p (graphState g z₀ w) 2 • tangent g z = _
  rw [hf₂]
  congr 1
  funext i
  rw [hr, hbase]
  fin_cases i
  · change coord (f21 p (g.x z, g.y z, z)) 0 + _ = rowTangent g z₀ w 0 ⬝ᵥ w.2
    rw [hpair.2.2.2.1, zero_add]
    rfl
  · change coord (f21 p (g.x z, g.y z, z)) 1 + _ = rowTangent g z₀ w 1 ⬝ᵥ w.2
    rw [hpair.2.2.2.2, zero_add]
    rfl

private theorem rowTangent_at_zero {p : Coeff21} (g : PositiveGraph p) (z₀ : ℝ)
    (i : Species) (j : Fin 2) :
    rowTangent g z₀ 0 i j = J21 p (g.x z₀, g.y z₀, z₀) i j.castSucc := by
  have h := congrFun (congrFun (projectedPartials_eq_J21_columns p 2
    (g.x z₀, g.y z₀, z₀)) j) i
  fin_cases j <;>
    simpa [rowTangent, projectedPair, freeSpecies, SegreFiber.partialU, SegreFiber.partialV,
      Matrix.mulVec, dotProduct, Fin.sum_univ_succ, coord, Matrix.map_apply] using h

/-- The inverse state chart is smooth while the free coordinate is in the graph domain. -/
theorem graphState_contDiffAt {p : Coeff21} (g : PositiveGraph p) (z₀ : ℝ)
    {w : CenterState} (hz : z₀ + w.1 ∈ g.domain) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (graphState g z₀) w := by
  have hx : ContDiffAt ℝ n g.x (z₀ + w.1) := (g.x_analytic _ hz).contDiffAt
  have hy : ContDiffAt ℝ n g.y (z₀ + w.1) := (g.y_analytic _ hz).contDiffAt
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · change ContDiffAt ℝ n (fun w => g.x (z₀ + w.1) + w.2 0) w
    fun_prop
  · change ContDiffAt ℝ n (fun w => g.y (z₀ + w.1) + w.2 1) w
    fun_prop
  · change ContDiffAt ℝ n (fun w => z₀ + w.1) w
    fun_prop

private theorem tangent_contDiffAt {p : Coeff21} (g : PositiveGraph p) {z : ℝ}
    (hz : z ∈ g.domain) {n : WithTop ℕ∞} : ContDiffAt ℝ n (tangent g) z := by
  have hx : ContDiffAt ℝ n (deriv g.x) z := (g.x_analytic z hz).deriv.contDiffAt
  have hy : ContDiffAt ℝ n (deriv g.y) z := (g.y_analytic z hz).deriv.contDiffAt
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact hx
  · exact hy

/-- The chart field is smooth wherever the reconstructed graph is analytic. -/
theorem graphField_contDiffAt {p : Coeff21} (g : PositiveGraph p) (z₀ : ℝ)
    {w : CenterState} (hz : z₀ + w.1 ∈ g.domain) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (graphField g z₀) w := by
  have hstate := graphState_contDiffAt g z₀ hz (n := n)
  have hf := (physicalField_smooth p).of_le (show n ≤ ⊤ from le_top)
  have ht := tangent_contDiffAt g hz (n := n)
  unfold graphField
  fun_prop

private theorem rowTangent_contDiffAt {p : Coeff21} (g : PositiveGraph p) (z₀ : ℝ)
    {w : CenterState} (hz : z₀ + w.1 ∈ g.domain) {n : WithTop ℕ∞} (i : Species) (j : Fin 2) :
    ContDiffAt ℝ n (fun w => rowTangent g z₀ w i j) w := by
  have hx : ContDiffAt ℝ n g.x (z₀ + w.1) := (g.x_analytic _ hz).contDiffAt
  have hy : ContDiffAt ℝ n g.y (z₀ + w.1) := (g.y_analytic _ hz).contDiffAt
  let P := fun k => projectedMatrix p 2 i k
  have hp (k : Fin 4) : ContDiff ℝ n (P k).eval := by
    have ha (a b : ℝ) : ContDiff ℝ n (fun z => (C a + C b * X).eval z) := by
      simp only [eval_add, eval_mul, eval_C, eval_X]
      fun_prop
    fin_cases k
    · exact ha _ _
    · exact ha _ _
    · exact ha _ _
    · change ContDiff ℝ n (fun z => (C _).eval z)
      simp only [eval_C]
      exact contDiff_const
  fin_cases j
  · change ContDiffAt ℝ n (fun w =>
      (P 1).eval (z₀ + w.1) + (P 3).eval (z₀ + w.1) * (g.y (z₀ + w.1) + w.2 1)) w
    fun_prop
  · change ContDiffAt ℝ n (fun w =>
      (P 2).eval (z₀ + w.1) + (P 3).eval (z₀ + w.1) * g.x (z₀ + w.1)) w
    fun_prop

private theorem tangent_block_charpoly (J : Matrix Species Species ℝ) (v : Transverse)
    (hker : J *ᵥ ![v 0, v 1, 1] = 0) :
    let M := Matrix.of fun (i j : Fin 2) => J i.castSucc j.castSucc - v i * J 2 j.castSucc
    J.charpoly = M.charpoly * X := by
  have h (i : Species) : J i 2 = -(J i 0 * v 0 + J i 1 * v 1) := by
    have e := congrFun hker i
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at e
    linarith only [e]
  dsimp only
  simp [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_three, Matrix.det_fin_two,
    Matrix.sub_apply, Matrix.scalar_apply, RingHom.mapMatrix_apply, Matrix.map_apply, h]
  ring

private theorem tangent_block_det (J : Matrix Species Species ℝ) (v : Transverse)
    (hker : J *ᵥ ![v 0, v 1, 1] = 0) :
    let M := Matrix.of fun (i j : Fin 2) => J i.castSucc j.castSucc - v i * J 2 j.castSucc
    M.det = rhA2 J := by
  have h (i : Species) : J i 2 = -(J i 0 * v 0 + J i 1 * v 1) := by
    have e := congrFun hker i
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at e
    linarith only [e]
  dsimp only
  rw [Matrix.det_fin_two]
  change (J 0 0 - v 0 * J 2 0) * (J 1 1 - v 1 * J 2 1) -
    (J 0 1 - v 0 * J 2 1) * (J 1 0 - v 1 * J 2 0) = rhA2 J
  simp only [rhA2, principalMinors₂, h]
  ring

private theorem dot_line_derivative (B : ℝ → Transverse) (hB : DifferentiableAt ℝ B 0)
    (u : Transverse) :
    HasDerivAt (fun t => B t ⬝ᵥ (t • u)) (B 0 ⬝ᵥ u) 0 := by
  have ht (i : Fin 2) :
      HasDerivAt (fun t => B t i * (t * u i)) (B 0 i * u i) 0 := by
    have hb := (differentiableAt_pi.mp hB i).hasDerivAt
    simpa only [zero_mul, mul_zero, zero_add, add_zero, Pi.mul_def] using
      hb.mul (hasDerivAt_mul_const (u i))
  simpa only [dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, Pi.add_def] using
    (ht 0).add (ht 1)

private theorem graphField_fderiv {p : Coeff21} (g : PositiveGraph p) {z₀ : ℝ}
    (hz : z₀ ∈ g.domain) (hzero : residual g z₀ = 0) (hderiv : deriv (residual g) z₀ = 0)
    (u : CenterState) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := fun i j => rowTangent g z₀ 0 i.castSucc j
    let b := rowTangent g z₀ 0 2
    let M : Matrix (Fin 2) (Fin 2) ℝ := fun i j => A i j - tangent g z₀ i * b j
    fderiv ℝ (graphField g z₀) 0 u = (b ⬝ᵥ u.2, M *ᵥ u.2) := by
  dsimp only
  let F := graphField g z₀
  let A : CenterState → Matrix (Fin 2) (Fin 2) ℝ :=
    fun w i j => rowTangent g z₀ w i.castSucc j
  let b : CenterState → Transverse := fun w => rowTangent g z₀ w 2
  let M : Matrix (Fin 2) (Fin 2) ℝ :=
    fun i j => A 0 i j - tangent g z₀ i * b 0 j
  let γ : ℝ → CenterState := fun t => t • u
  let Z : ℝ → ℝ := fun t => z₀ + t * u.1
  let R : ℝ → ℝ := fun t => residual g (Z t) + b (γ t) ⬝ᵥ (t • u.2)
  have hγ : HasDerivAt γ u 0 := by
    simpa only [one_smul, γ] using (hasDerivAt_id' (0 : ℝ)).smul_const u
  have hZ : HasDerivAt Z u.1 0 := (hasDerivAt_mul_const u.1).const_add z₀
  have hZ₀ : Z 0 = z₀ := by simp [Z]
  have hR : HasDerivAt R (b 0 ⬝ᵥ u.2) 0 := by
    have hres : HasDerivAt (residual g) 0 (Z 0) := by
      rw [hZ₀, ← hderiv]
      exact (residual_analytic g z₀ hz).differentiableAt.hasDerivAt
    have hb : DifferentiableAt ℝ (fun t => b (γ t)) 0 := by
      apply differentiableAt_pi.mpr
      intro i
      have h := rowTangent_contDiffAt g z₀
        (w := γ 0) (by simpa [γ] using hz) (n := 1) 2 i
      exact (h.differentiableAt (by simp)).comp 0 hγ.differentiableAt
    simpa only [γ, zero_smul, zero_mul, zero_add, Function.comp_def, Pi.add_def, R] using
      (hres.comp 0 hZ).add (dot_line_derivative _ hb u.2)
  have hR₀ : R 0 = 0 := by simp [R, hZ₀, hzero]
  have hAU : HasDerivAt (fun t => A (γ t) *ᵥ (t • u.2)) (A 0 *ᵥ u.2) 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    have hA : DifferentiableAt ℝ (fun t => A (γ t) i) 0 := by
      apply differentiableAt_pi.mpr
      intro j
      have h := rowTangent_contDiffAt g z₀
        (w := γ 0) (by simpa [γ] using hz) (n := 1) i.castSucc j
      exact (h.differentiableAt (by simp)).comp 0 hγ.differentiableAt
    simpa only [Matrix.mulVec, γ, zero_smul] using dot_line_derivative _ hA u.2
  have hv : DifferentiableAt ℝ (fun t => tangent g (Z t)) 0 := by
    have h := tangent_contDiffAt g (z := Z 0) (hZ₀.symm ▸ hz) (n := 1)
    exact (h.differentiableAt (by simp)).comp 0 hZ.differentiableAt
  have hsub : HasDerivAt (fun t => A (γ t) *ᵥ (t • u.2) - R t • tangent g (Z t))
      (M *ᵥ u.2) 0 := by
    have hh := hAU.sub (hR.smul hv.hasDerivAt)
    rw [hR₀, hZ₀, zero_smul, zero_add] at hh
    have he : A 0 *ᵥ u.2 - (b 0 ⬝ᵥ u.2) • tangent g z₀ = M *ᵥ u.2 := by
      funext i
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, M]
      ring
    rw [he] at hh
    exact hh.congr_of_eventuallyEq (.of_forall fun _ => rfl)
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), Z t ∈ g.domain :=
    hZ.continuousAt.tendsto.eventually (hZ₀.symm ▸ g.domain_open.mem_nhds hz)
  have hfun : HasDerivAt (F ∘ γ) (b 0 ⬝ᵥ u.2, M *ᵥ u.2) 0 := by
    apply (hR.prodMk hsub).congr_of_eventuallyEq
    filter_upwards [hnear] with t ht
    simpa only [F, R, A, b, Z, γ, Function.comp_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      using graphField_formula g z₀ (γ t) ht
  have hFd : HasFDerivAt F (fderiv ℝ F 0) (γ 0) := by
    rw [show γ 0 = 0 from zero_smul _ _]
    have hc := graphField_contDiffAt g z₀ (w := 0) (by simpa using hz) (n := 1)
    exact (hc.differentiableAt (by simp)).hasFDerivAt
  exact (hFd.comp_hasDerivAt 0 hγ).unique hfun

set_option maxHeartbeats 600000 in
-- Elaborating the finite-matrix block and the two coordinate charts uses extra reduction.
/-- At a singular positive graph zero, the actual sheared graph field has
a center graph with stable transverse spectrum. Its scalar leading term has
the same order as the residual and coefficient multiplied by the ratio
of the positive implicit and transverse determinants. -/
theorem exists_physical_center_leading_order (existence : CenterManifoldExistence)
    {p : Coeff21} (g : PositiveGraph p) {z₀ : ℝ} (hz : z₀ ∈ g.domain)
    (hzero : residual g z₀ = 0) (hderiv : deriv (residual g) z₀ = 0)
    (hloss : ∀ i, 0 < negativeSum p (g.x z₀, g.y z₀, z₀) i)
    {m : ℕ} {a : ℝ} (hg : LeadingOrder (fun t => residual g (z₀ + t)) m a) :
    ∃ (q : Transverse →L[ℝ] ℝ) (h : ℝ → Transverse)
      (L M : Matrix (Fin 2) (Fin 2) ℝ),
      let G := fun w => shearEquiv q (graphField g z₀ ((shearEquiv q).symm w))
      ContDiffAt ℝ 2 G 0 ∧ CenterLinearPart G M ∧ CenterGraph G 2 h ∧
      0 < L.det ∧ 0 < M.det ∧
      LeadingOrder (fun s => (G (s, h s)).1) m (a * L.det / M.det) := by
  let x := (g.x z₀, g.y z₀, z₀)
  let J := J21 p x
  let F := graphField g z₀
  let A : CenterState → Matrix (Fin 2) (Fin 2) ℝ :=
    fun w i j => rowTangent g z₀ w i.castSucc j
  let b : CenterState → Transverse := fun w => rowTangent g z₀ w 2
  let v : ℝ → Transverse := fun t => tangent g (z₀ + t)
  let L := J.submatrix (Fin.castSucc : Fin 2 → Species) Fin.castSucc
  let M := Matrix.of fun (i j : Fin 2) => J i.castSucc j.castSucc - tangent g z₀ i * J 2 j.castSucc
  have hL : A 0 = L := by ext i j; exact rowTangent_at_zero g z₀ _ _
  have hM (i j : Fin 2) : M i j = L i j - v 0 i * b 0 j := by
    rw [show b 0 j = J 2 j.castSucc from rowTangent_at_zero g z₀ ..]
    simp [M, L, Matrix.submatrix_apply, v]
  have hLp : 0 < L.det := g.block_det_pos z₀ hz
  have hpos : IsPosSS21 p x := by
    obtain ⟨hz', hx, hy⟩ := g.positive_of_mem z₀ hz
    have hpair := (g.positive_pair_iff z₀ (g.x z₀) (g.y z₀)).mpr ⟨hz, rfl, rfl⟩
    refine ⟨⟨hx, hy, hz'⟩, state_ext fun i => ?_⟩
    fin_cases i
    · exact hpair.2.2.2.1
    · exact hpair.2.2.2.2
    · exact hzero
  have hJ₀ : detJ21 p x = 0 := by
    dsimp only [x]
    rw [detJ21_eq_block_mul_residual_deriv g hz, hderiv, mul_zero]
  have hker : J *ᵥ ![tangent g z₀ 0, tangent g z₀ 1, 1] = 0 := by
    have ht := jacobian_mul_graph_tangent g hz
    have hzeroVec : (![0, 0, 0] : Vec) = 0 := by ext i; fin_cases i <;> rfl
    rw [hderiv, hzeroVec] at ht
    exact ht
  have hMp : 0 < M.det := by
    rw [tangent_block_det J _ hker]
    have h0 := principal_minor_nonneg p hpos 0 2
    have h1 := principal_minor_nonneg p hpos 1 2
    have hl := hLp
    rw [Matrix.det_fin_two] at hl
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hl h0) h1
  have hspec (w : ℂ) (hw : M.charpoly.eval₂ _root_.Complex.ofRealHom w = 0) : w.re < 0 := by
    have hn : w ≠ 0 := by
      intro e
      subst w
      rw [eval₂_at_zero, coeff_zero_eq_eval_zero, Matrix.eval_charpoly] at hw
      have he : ((Matrix.scalar (Fin 2)) (0 : ℝ) - M).det = M.det := by
        simp [Matrix.det_neg]
      exact hMp.ne' (_root_.Complex.ofReal_eq_zero.mp (he ▸ hw))
    apply (singular_pos_block_spectrum p hpos hloss hJ₀ hLp).2 w hn
    rw [tangent_block_charpoly J _ hker, eval₂_mul, hw, zero_mul]
  have hF₀ : F 0 = 0 := by
    have he := graphField_formula g z₀ (0 : CenterState) (by simpa using hz)
    change graphField g z₀ 0 = (0, 0)
    rw [he]
    change (residual g (z₀ + 0) + b 0 ⬝ᵥ (0 : Transverse),
      A 0 *ᵥ (0 : Transverse) -
        (residual g (z₀ + 0) + b 0 ⬝ᵥ (0 : Transverse)) • v 0) = (0, 0)
    simp [hzero]
  have hFder (u : CenterState) : fderiv ℝ F 0 u = (b 0 ⬝ᵥ u.2, M *ᵥ u.2) := by
    have he := graphField_fderiv g hz hzero hderiv u
    have hmat : M = (fun i j => rowTangent g z₀ 0 i.castSucc j -
        tangent g z₀ i * rowTangent g z₀ 0 2 j) := by
      ext i j
      rw [rowTangent_at_zero, rowTangent_at_zero]
      rfl
    rw [hmat]
    exact he
  obtain ⟨q, hG, hlinear⟩ := exists_block_diagonal_center_field F M (b 0) (n := 2)
    (by norm_num) (graphField_contDiffAt g z₀ (by simpa using hz)) hF₀ hFder hMp.ne' hspec
  let G := fun w => shearEquiv q (F ((shearEquiv q).symm w))
  obtain ⟨h, hh⟩ := existence G M 2 (by norm_num) hG hlinear
  refine ⟨q, h, L, M, hG, hlinear, hh, hLp, hMp, ?_⟩
  have hA : ContinuousAt A 0 := by
    change ContinuousAt (fun (w : CenterState) (i j : Fin 2) => rowTangent g z₀ w i.castSucc j) 0
    apply continuousAt_pi.mpr
    intro i
    apply continuousAt_pi.mpr
    intro j
    exact (rowTangent_contDiffAt g z₀ (by simpa using hz) (n := 0) i.castSucc j).continuousAt
  have hb : ContinuousAt b 0 := by
    apply continuousAt_pi.mpr
    intro j
    exact (rowTangent_contDiffAt g z₀ (by simpa using hz) (n := 0) 2 j).continuousAt
  have hv : ContinuousAt v 0 := by
    have ht := (tangent_contDiffAt g hz (n := 0)).continuousAt
    have ha : ContinuousAt (fun t : ℝ => z₀ + t) 0 := by fun_prop
    exact ht.comp_of_eq ha (add_zero _)
  have hchart : ∀ᶠ w in 𝓝 (0 : CenterState),
      F w = (residual g (z₀ + w.1) + b w ⬝ᵥ w.2,
        A w *ᵥ w.2 - (residual g (z₀ + w.1) + b w ⬝ᵥ w.2) • v w.1) := by
    have ht : Tendsto (fun w : CenterState => z₀ + w.1) (𝓝 0) (𝓝 z₀) := by
      have hc : ContinuousAt (fun w : CenterState => z₀ + w.1) 0 := by fun_prop
      simpa using hc.tendsto
    exact (ht.eventually (g.domain_open.mem_nhds hz)).mono fun w hw => graphField_formula g z₀ w hw
  exact center_leading_order_of_invariance F q _ A b v hA hb hv hchart L M hL hM hLp hMp h hh hg

/-- An odd negative leading term gives an attractor of the sheared physical
graph field. The chart and shear keep the original time variable. -/
theorem graphChart_attractor_of_downward_crossing
    (existence : CenterManifoldExistence) (transfer : CenterManifoldReduction)
    (phase : ScalarPhaseLine) {p : Coeff21} (g : PositiveGraph p) {z₀ : ℝ}
    (hz : z₀ ∈ g.domain) (hzero : residual g z₀ = 0) (hderiv : deriv (residual g) z₀ = 0)
    (hloss : ∀ i, 0 < negativeSum p (g.x z₀, g.y z₀, z₀) i)
    {m : ℕ} {a : ℝ} (hg : LeadingOrder (fun t => residual g (z₀ + t)) m a)
    (hm : Odd m) (ha : a < 0) :
    ∃ q : Transverse →L[ℝ] ℝ,
      AsymptoticallyStableIn
        (fun w => shearEquiv q (graphField g z₀ ((shearEquiv q).symm w))) univ 0 := by
  obtain ⟨q, h, L, M, hG, hlinear, hgraph, hL, hM, hlead⟩ :=
    exists_physical_center_leading_order existence g hz hzero hderiv hloss hg
  let G := fun w => shearEquiv q (graphField g z₀ ((shearEquiv q).symm w))
  have hc : ContDiffAt ℝ 1 (fun t => (G (t, h t)).1) 0 := by
    have hh := hgraph.1.of_le (show (1 : WithTop ℕ∞) ≤ (2 : ℕ) from by norm_num)
    have hpair : ContDiffAt ℝ 1 (fun t => (t, h t)) 0 := contDiffAt_id.prodMk hh
    have hG' : ContDiffAt ℝ 1 G (((0 : ℝ), h 0) : CenterState) := by
      rw [show ((0 : ℝ), h 0) = (0 : CenterState) from by simp [hgraph.2.1]]
      exact hG.of_le (show (1 : WithTop ℕ∞) ≤ 2 from by norm_num)
    exact (hG'.comp 0 hpair).fst
  have h0 : (G (0, h 0)).1 = 0 := by
    rw [show ((0 : ℝ), h 0) = 0 from by simp [hgraph.2.1], show G 0 = 0 from hlinear.1]
    rfl
  have hneg : a * L.det / M.det < 0 := div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos ha hL) hM
  have hscalar := (scalar_attractor_of_leading_order_iff phase hc h0 hneg.ne hlead).mpr ⟨hm, hneg⟩
  exact ⟨q, (transfer G M 2 h (by norm_num) hG hlinear hgraph).1 hscalar⟩

end ZeroOneCRNT.StabilityCeilingPhysicalCenter
