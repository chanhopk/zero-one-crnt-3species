module

public import ZeroOneCRNT.StabilityCeilingDynamics
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.TietzeExtension
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

set_option linter.style.header false

/-! Stability persistence steps using the shared degree and Sard inputs. -/

@[expose] public section

namespace ZeroOneCRNT.StabilityCeilingDegree

open Set Metric LowMixed MeasureTheory

/-- The straight-line perturbation is admissible if the boundary change in
the vector field is strictly smaller in norm than the field being perturbed. -/
theorem degree_eq_of_boundary_perturbation (D : DegreeFacts) {U : Set Vec} {F G : Vec → Vec}
    (ho : IsOpen U) (hc : IsCompact (closure U)) (hF : Continuous F) (hG : Continuous G)
    (hclose : ∀ u ∈ frontier U, ‖G u - F u‖ < ‖F u‖) : D.degree F U = D.degree G U := by
  let H : ℝ × Vec → Vec := fun t => F t.2 + t.1 • (G t.2 - F t.2)
  have hcon : Continuous H := (hF.comp continuous_snd).add
    (continuous_fst.smul ((hG.comp continuous_snd).sub (hF.comp continuous_snd)))
  have hnz (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (u : Vec) (hu : u ∈ frontier U) : H (t, u) ≠ 0 := by
    intro he
    have hnorm : ‖F u‖ = ‖t • (G u - F u)‖ := by
      have he' : F u = -(t • (G u - F u)) := eq_neg_of_add_eq_zero_left he
      exact (congrArg norm he').trans (norm_neg _)
    have ht' : ‖t‖ ≤ 1 := by rw [Real.norm_eq_abs, abs_of_nonneg ht.1]; exact ht.2
    rw [norm_smul] at hnorm
    have hle : ‖F u‖ ≤ ‖G u - F u‖ :=
      hnorm.trans_le (mul_le_of_le_one_left (norm_nonneg (G u - F u)) ht')
    exact (not_le_of_gt (hclose u hu)) hle
  simpa [H, sub_eq_add_neg, add_comm] using D.homotopy U H ho hc hcon hnz

/-- At a regular value, degree `−1` forces a negative-determinant zero. -/
theorem exists_negative_det_of_degree_neg_one (D : DegreeFacts) {U : Set Vec} {F : Vec → Vec}
    (roots : Finset Vec) (ho : IsOpen U) (hc : IsCompact (closure U)) (hF : ContDiff ℝ 1 F)
    (hnz : ∀ u ∈ frontier U, F u ≠ 0) (hroots : ∀ u, u ∈ roots ↔ u ∈ U ∧ F u = 0)
    (hreg : ∀ u ∈ roots, detAt F u ≠ 0) (hdeg : D.degree F U = -1) :
    ∃ u ∈ U, F u = 0 ∧ detAt F u < 0 := by
  classical
  by_contra! hn
  have hsign (u : Vec) (hu : u ∈ roots) : index F u = 1 := by
    obtain ⟨huU, huF⟩ := (hroots u).mp hu
    simp [index, not_lt_of_ge (hn u huU huF)]
  rw [D.regular_sum U F roots ho hc hF hnz hroots hreg] at hdeg
  have hnonneg : 0 ≤ ∑ u ∈ roots, index F u :=
    Finset.sum_nonneg fun u hu => hsign u hu ▸ (by norm_num : (0 : ℤ) ≤ 1)
  omega

/-- The shared equidimensional Sard input gives arbitrarily close regular
targets without any genericity claim about the particular coefficients. -/
theorem arbitrarily_close_regular_values (sard : SardFacts) {U : Set Vec} {F : Vec → Vec}
    (ho : IsOpen U) (hF : ContDiffOn ℝ ⊤ F U) (target : Vec) {ε : ℝ} (hε : 0 < ε) :
    ∃ y ∈ ball target ε, ∀ x ∈ U, F x = y → Function.Surjective (fderiv ℝ F x) := by
  by_contra! hn
  have hsub : ball target ε ⊆ F '' {x ∈ U | ¬ Function.Surjective (fderiv ℝ F x)} := by
    intro y hy
    obtain ⟨x, hx, he, hder⟩ := hn y hy
    exact ⟨x, ⟨hx, hder⟩, he⟩
  have hlo := measure_mono (μ := volume) hsub
  rw [sard 3 U F ho hF] at hlo
  exact (not_le_of_gt (measure_ball_pos volume target hε)) hlo

/-- Restricting a homotopy to the closed cylinder suffices for the shared
degree interface. Tietze extension supplies a globally continuous map. -/
theorem degree_eq_of_closed_cylinder_homotopy (D : DegreeFacts) {U : Set Vec} {F G : Vec → Vec}
    (ho : IsOpen U) (hc : IsCompact (closure U)) (hF : Continuous F) (hG : Continuous G)
    (H : ℝ × Vec → Vec) (hH : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ closure U))
    (h0 : ∀ u ∈ closure U, H (0, u) = F u) (h1 : ∀ u ∈ closure U, H (1, u) = G u)
    (hnz : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ frontier U, H (t, u) ≠ 0) :
    D.degree F U = D.degree G U := by
  let C : Set (ℝ × Vec) := Icc (0 : ℝ) 1 ×ˢ closure U
  have hc' : IsClosed C := isClosed_Icc.prod isClosed_closure
  let K : C(C, Vec) := ⟨fun x => H x, continuousOn_iff_continuous_domRestrict.mp hH⟩
  obtain ⟨J, hJ⟩ := K.exists_restrict_eq hc'
  have hJ' (x : ℝ × Vec) (hx : x ∈ C) : J x = H x :=
    DFunLike.congr_fun hJ (⟨x, hx⟩ : C)
  have hslice (t : ℝ) : Continuous (fun u => J (t, u)) :=
    J.continuous.comp (continuous_const.prodMk continuous_id)
  have ht0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have ht1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hfront (u : Vec) (hu : u ∈ frontier U) : u ∈ closure U := frontier_subset_closure hu
  have hnz0 (u : Vec) (hu : u ∈ frontier U) : F u ≠ 0 := h0 u (hfront u hu) ▸ hnz 0 ht0 u hu
  have hnz1 (u : Vec) (hu : u ∈ frontier U) : G u ≠ 0 := h1 u (hfront u hu) ▸ hnz 1 ht1 u hu
  calc
    D.degree F U = D.degree (fun u => J (0, u)) U := by
      apply degree_eq_of_boundary_perturbation D ho hc hF (hslice 0)
      intro u hu
      rw [hJ' (0, u) ⟨ht0, hfront u hu⟩, h0 u (hfront u hu), sub_self, norm_zero]
      exact norm_pos_iff.mpr (hnz0 u hu)
    _ = D.degree (fun u => J (1, u)) U := by
      apply D.homotopy U J ho hc J.continuous
      intro t ht u hu
      rw [hJ' (t, u) ⟨ht, hfront u hu⟩]
      exact hnz t ht u hu
    _ = D.degree G U := by
      symm
      apply degree_eq_of_boundary_perturbation D ho hc hG (hslice 1)
      intro u hu
      rw [hJ' (1, u) ⟨ht1, hfront u hu⟩, h1 u (hfront u hu), sub_self, norm_zero]
      exact norm_pos_iff.mpr (hnz1 u hu)

/-- A continuous map sending a closed ball into its interior has degree `−1`
after subtracting the identity, in the convention for the vector field. -/
theorem degree_neg_one_of_trapping_map (D : DegreeFacts) {G : Vec → Vec} (hG : Continuous G)
    (p : Vec) {radius : ℝ} (hr : 0 < radius)
    (hmap : MapsTo G (closure (ball p radius)) (ball p radius)) :
    D.degree (fun u => G u - u) (ball p radius) = -1 := by
  classical
  let U := ball p radius
  let K : Vec → Vec := (fun _ => p) - id
  have hK : K = fun u => p - u := by funext u; simp [K, Pi.sub_apply]
  let H : ℝ × Vec → Vec := fun t => (1 - t.1) • G t.2 + t.1 • p - t.2
  have hp : p ∈ U := mem_ball_self hr
  have hcompact : IsCompact (closure U) := (isCompact_closedBall p radius).of_isClosed_subset
    isClosed_closure (closure_minimal ball_subset_closedBall isClosed_closedBall)
  have hnmem {u : Vec} (hu : u ∈ frontier U) : u ∉ U := by
    rw [frontier, isOpen_ball.interior_eq] at hu
    exact hu.2
  have hcont : Continuous H := ((((continuous_const.sub continuous_fst).smul
    (hG.comp continuous_snd))).add (continuous_fst.smul continuous_const)).sub continuous_snd
  have hnz (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (u : Vec) (hu : u ∈ frontier U) : H (t, u) ≠ 0 := by
    intro he
    have hcombo : (1 - t) • G u + t • p ∈ U :=
      convex_ball p radius (hmap (frontier_subset_closure hu)) hp
        (sub_nonneg.mpr ht.2) ht.1 (by ring)
    change (1 - t) • G u + t • p - u = 0 at he
    rw [sub_eq_zero.mp he] at hcombo
    exact hnmem hu hcombo
  have hdeg : D.degree (fun u => G u - u) U = D.degree K U := by
    simpa [H, hK] using D.homotopy U H isOpen_ball hcompact hcont hnz
  have hdet (u : Vec) : detAt K u = -1 := by
    have hd : HasFDerivAt K (-(ContinuousLinearMap.id ℝ Vec)) u := by
      simpa only [K, zero_sub] using (hasFDerivAt_const p u).sub (hasFDerivAt_id u)
    have hJ : jac K u = -(1 : Matrix Species Species ℝ) := by
      ext i j
      simp [jac, hd.fderiv, Pi.single_apply, Matrix.one_apply]
    norm_num [detAt, hJ, Matrix.det_neg, Fintype.card_fin]
  have hreg : ∀ u ∈ ({p} : Finset Vec), detAt K u ≠ 0 := by
    intro u _
    rw [hdet]
    norm_num
  have hKdiff : ContDiff ℝ 1 K := by rw [hK]; fun_prop
  rw [hdeg, D.regular_sum U K {p} isOpen_ball hcompact hKdiff _ _ hreg]
  · simp [index, hdet]
  · intro u hu he
    change p - u = 0 at he
    exact hnmem hu ((sub_eq_zero.mp he) ▸ hp)
  · intro u
    simp only [Finset.mem_singleton, K, Pi.sub_apply, id_eq, sub_eq_zero]
    exact ⟨fun h => ⟨h.symm ▸ hp, h.symm⟩, fun h => h.2.symm⟩

end ZeroOneCRNT.StabilityCeilingDegree
