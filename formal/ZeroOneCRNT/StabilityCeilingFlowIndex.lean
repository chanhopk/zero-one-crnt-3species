module

public import ZeroOneCRNT.StabilityCeilingFlow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Bochner.Set

set_option linter.style.header false

/-! The local Brouwer degree of an asymptotically stable equilibrium. -/

@[expose] public section

namespace ZeroOneCRNT.StabilityCeilingFlowIndex

open Filter Set Metric MeasureTheory LowMixed StabilityCeilingDynamics
  StabilityCeilingFlow StabilityCeilingDegree
open scoped Topology Interval

private theorem extend_closed {X : Type*} [TopologicalSpace X] [NormalSpace X]
    {C : Set X} {F : X → Vec} (hC : IsClosed C) (hF : ContinuousOn F C) :
    ∃ G : X → Vec, Continuous G ∧ EqOn G F C := by
  let f : C(C, Vec) := ⟨fun x => F x, continuousOn_iff_continuous_domRestrict.mp hF⟩
  obtain ⟨g, hg⟩ := f.exists_restrict_eq hC
  exact ⟨g, g.continuous, fun x hx => DFunLike.congr_fun hg (⟨x, hx⟩ : C)⟩

private theorem equilibrium_eq_limit {F : Vec → Vec} {U : Set Vec} (flow : LocalFlow F U)
    {γ : ℝ → Vec} {x p : Vec} (hγ : ForwardSolution F U x γ) (hlim : Tendsto γ atTop (𝓝 p))
    (he : F x = 0) : x = p := by
  by_contra hne
  have hxU : x ∈ U := by simpa [hγ.1] using hγ.2.1 (show (0 : ℝ) ∈ Ici 0 from le_rfl)
  have hconst : ForwardSolution F U x (fun _ => x) := by
    refine ⟨rfl, fun _ _ => hxU, ?_⟩
    intro s _
    change HasDerivWithinAt (fun _ => x) (F x) (Ici 0) s
    rw [he]
    exact (hasDerivAt_const s x).hasDerivWithinAt
  exact flow_ne_initial_of_convergence flow hγ hlim hne (zero_lt_one : (0 : ℝ) < 1)
    (flow.agrees_forward x (fun _ => x) hconst 1 zero_le_one).2

/-- Degree of the field on a ball whose closure lies in the basin of its
asymptotically stable center. The homotopy uses the displacement normalized
by elapsed time, constructed as an integral at time zero as well. -/
theorem degree_neg_one_of_attraction_on_closed_ball (D : DegreeFacts)
    {F : Vec → Vec} {U : Set Vec} (flow : LocalFlow F U) (hF : Continuous F)
    {p : Vec} (hst : LyapunovStableIn F U p) {r : ℝ} (hr : 0 < r)
    (hbasin : ∀ x ∈ closure (ball p r),
      ∃ γ, ForwardSolution F U x γ ∧ Tendsto γ atTop (𝓝 p)) :
    D.degree F (ball p r) = -1 := by
  let V := ball p r
  let K := closure V
  let S : Set (ℝ × Vec) := Icc (0 : ℝ) 1 ×ˢ K
  let I : Set ℝ := Icc 0 1
  have hK : IsCompact K := (isCompact_closedBall p r).of_isClosed_subset isClosed_closure
    (closure_minimal ball_subset_closedBall isClosed_closedBall)
  obtain ⟨T, hT, htrap⟩ := exists_trapping_time flow hst hK hbasin hr
  have hdom (x : Vec) (hx : x ∈ K) (t : ℝ) (ht : 0 ≤ t) : (t, x) ∈ flow.domain := by
    obtain ⟨γ, hγ, _⟩ := hbasin x hx
    exact (flow.agrees_forward x γ hγ t ht).1
  have hΦ0 (x : Vec) (hx : x ∈ K) : flow.value (0, x) = x := by
    obtain ⟨γ, hγ, _⟩ := hbasin x hx
    exact (flow.agrees_forward x γ hγ 0 le_rfl).2.trans hγ.1
  let P : (ℝ × Vec) × ℝ → ℝ × Vec := fun u => (u.1.1 * T * u.2, u.1.2)
  have hP : Continuous P := by dsimp [P]; fun_prop
  have hmP : MapsTo P (S ×ˢ I) flow.domain := by
    intro u hu
    exact hdom u.1.2 hu.1.2 _ (mul_nonneg (mul_nonneg hu.1.1.1 hT.le) hu.2.1)
  let integrand := fun u : (ℝ × Vec) × ℝ => F (flow.value (P u))
  have hci : ContinuousOn integrand (S ×ˢ I) :=
    hF.continuousOn.comp (flow.continuousOn_value.comp hP.continuousOn hmP) (mapsTo_univ _ _)
  obtain ⟨J, hJ, heJ⟩ := extend_closed ((isClosed_Icc.prod isClosed_closure).prod isClosed_Icc) hci
  let A := fun u : ℝ × Vec => ∫ s in (0 : ℝ)..1, integrand (u, s)
  have heA : EqOn (fun u => ∫ s in I, J (u, s)) A S := by
    intro u hu
    change (∫ s in I, J (u, s)) = ∫ s in (0 : ℝ)..1, integrand (u, s)
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    exact setIntegral_congr_fun measurableSet_Icc fun s hs => heJ ⟨hu, hs⟩
  have hAc : ContinuousOn A S :=
    (continuous_parametric_integral_of_continuous (f := fun u s => J (u, s)) hJ
      (s := I) isCompact_Icc).continuousOn.congr (fun _ h => (heA h).symm)
  have hAx (u : ℝ × Vec) (hu : u ∈ S) :
      (u.1 * T) • A u = flow.value (u.1 * T, u.2) - u.2 := by
    have hcont : ContinuousOn (fun s => integrand (u, s)) I :=
      hci.comp (continuous_const.prodMk continuous_id).continuousOn (fun s hs => ⟨hu, hs⟩)
    have hderiv (s : ℝ) (hs : s ∈ uIcc (0 : ℝ) 1) :
        HasDerivAt (fun v => flow.value (u.1 * T * v, u.2))
          ((u.1 * T) • integrand (u, s)) s := by
      have hmem : s ∈ I := by simpa [I, uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hs
      have hd := flow.hasDerivAt_solution _ _ (hmP (show (u, s) ∈ S ×ˢ I from ⟨hu, hmem⟩))
      simpa only [P, integrand, Function.comp_def, mul_one] using
        hd.scomp s ((hasDerivAt_id s).const_mul (u.1 * T))
    have hscaled : ContinuousOn (fun s => (u.1 * T) • integrand (u, s)) I :=
      hcont.fun_const_smul (u.1 * T)
    have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hscaled.intervalIntegrable_of_Icc zero_le_one)
    rw [intervalIntegral.integral_smul, mul_one, mul_zero, hΦ0 u.2 hu.2] at hft
    exact hft
  have hA0 (x : Vec) (hx : x ∈ K) : A (0, x) = F x := by
    change (∫ s in (0 : ℝ)..1, F (flow.value (0 * T * s, x))) = F x
    simp [hΦ0 x hx]
  let H : ℝ × Vec → Vec := fun u => (1 - u.1 + u.1 * T) • A u
  have hH : ContinuousOn H S := by
    have hc : Continuous (fun u : ℝ × Vec => 1 - u.1 + u.1 * T) := by fun_prop
    exact hc.continuousOn.fun_smul hAc
  have hTc : ContinuousOn (fun x => flow.value (T, x)) K :=
    flow.continuousOn_value.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x hx => hdom x hx T hT.le)
  obtain ⟨G, hG, heG⟩ := extend_closed isClosed_closure hTc
  have hH₀ (x : Vec) (hx : x ∈ K) : H (0, x) = F x := by simp [H, hA0 x hx]
  have hH₁ (x : Vec) (hx : x ∈ K) : H (1, x) = G x - x := by
    have hmem : (1, x) ∈ S := ⟨⟨zero_le_one, le_rfl⟩, hx⟩
    simpa [H, heG hx] using hAx (1, x) hmem
  have hnz (t : ℝ) (ht : t ∈ I) (x : Vec) (hx : x ∈ frontier V) : H (t, x) ≠ 0 := by
    have hxK := frontier_subset_closure hx
    have hxp : x ≠ p := by
      intro he
      have hnot : x ∉ V := by
        rw [frontier, isOpen_ball.interior_eq] at hx
        exact hx.2
      exact hnot (he ▸ mem_ball_self hr)
    obtain ⟨γ, hγ, hlim⟩ := hbasin x hxK
    rcases eq_or_lt_of_le ht.1 with rfl | htpos
    · rw [hH₀ x hxK]
      exact fun he => hxp (equilibrium_eq_limit flow hγ hlim he)
    · intro hz
      have hscale : 0 < 1 - t + t * T := add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht.2)
        (mul_pos htpos hT)
      have ha : A (t, x) = 0 := (smul_eq_zero.mp hz).resolve_left hscale.ne'
      have hdispl := hAx (t, x) ⟨ht, hxK⟩
      rw [ha, smul_zero] at hdispl
      exact flow_ne_initial_of_convergence flow hγ hlim hxp (mul_pos htpos hT)
        (sub_eq_zero.mp hdispl.symm)
  exact (degree_eq_of_closed_cylinder_homotopy D isOpen_ball hK hF
    (hG.sub continuous_id) H hH hH₀ hH₁ hnz).trans
    (degree_neg_one_of_trapping_map D hG p hr (fun x hx => heG hx ▸ htrap x hx))

/-- Every positive-radius ball small enough to lie in the basin carries local
degree `−1`, including at a singular attractor. -/
theorem has_local_degree_neg_one (D : DegreeFacts) (existence : LocalFlowExistence)
    {F : Vec → Vec} {U : Set Vec} (hU : IsOpen U) (hF : ContDiff ℝ 1 F)
    {p : Vec} (hp : AsymptoticallyStableIn F U p) :
    ∃ δ > 0, ∀ r ∈ Ioo 0 δ, D.degree F (ball p r) = -1 := by
  obtain ⟨flow⟩ := existence F U hF hU
  obtain ⟨δ, hδ, hbasin⟩ := hp.2.2.2
  refine ⟨δ, hδ, fun r hr => degree_neg_one_of_attraction_on_closed_ball D flow hF.continuous
    hp.2.2.1 hr.1 (fun x hx => ?_)⟩
  have hx' := (closure_minimal ball_subset_closedBall isClosed_closedBall) hx
  exact hbasin x ((mem_closedBall.mp hx').trans_lt hr.2)

/-- All sufficiently small balls around an attractor have zero-free boundary. -/
theorem no_small_boundary_zero_at_attractor (existence : LocalFlowExistence)
    {F : Vec → Vec} {U : Set Vec} (hU : IsOpen U) (hF : ContDiff ℝ 1 F)
    {p : Vec} (hp : AsymptoticallyStableIn F U p) :
    ∃ δ > 0, ∀ r ∈ Ioo 0 δ, ∀ x ∈ frontier (ball p r), F x ≠ 0 := by
  obtain ⟨flow⟩ := existence F U hF hU
  obtain ⟨δ, hδ, hbasin⟩ := hp.2.2.2
  refine ⟨δ, hδ, fun r hr x hx he => ?_⟩
  have hxK := frontier_subset_closure hx
  have hx' := (closure_minimal ball_subset_closedBall isClosed_closedBall) hxK
  obtain ⟨γ, hγ, hlim⟩ := hbasin x ((mem_closedBall.mp hx').trans_lt hr.2)
  have hxp := equilibrium_eq_limit flow hγ hlim he
  rw [frontier, isOpen_ball.interior_eq] at hx
  subst x
  exact hx.2 (mem_ball_self hr.1)

/-- At a regular attractor, the singleton regular degree computation forces a
strictly negative determinant. -/
theorem det_neg_of_regular_attractor (D : DegreeFacts) (existence : LocalFlowExistence)
    {F : Vec → Vec} {U : Set Vec} (hU : IsOpen U) (hF : ContDiff ℝ 1 F)
    {p : Vec} (hp : AsymptoticallyStableIn F U p) (hreg : detAt F p ≠ 0) : detAt F p < 0 := by
  classical
  obtain ⟨flow⟩ := existence F U hF hU
  obtain ⟨δ, hδ, hbasin⟩ := hp.2.2.2
  let V := ball p (δ / 2)
  have hδ2 : 0 < δ / 2 := half_pos hδ
  have hpV : p ∈ V := mem_ball_self hδ2
  have hsub : closure V ⊆ ball p δ := by
    intro x hx
    have hx' := (closure_minimal ball_subset_closedBall isClosed_closedBall) hx
    exact (mem_closedBall.mp hx').trans_lt (half_lt_self hδ)
  have huniq (x : Vec) (hx : x ∈ closure V) (he : F x = 0) : x = p := by
    obtain ⟨γ, hγ, hlim⟩ := hbasin x (hsub hx)
    exact equilibrium_eq_limit flow hγ hlim he
  have hnz (x : Vec) (hx : x ∈ frontier V) : F x ≠ 0 := by
    intro he
    have hxp := huniq x (frontier_subset_closure hx) he
    rw [frontier, isOpen_ball.interior_eq] at hx
    subst x
    exact hx.2 hpV
  have hcompact : IsCompact (closure V) := (isCompact_closedBall p (δ / 2)).of_isClosed_subset
    isClosed_closure (closure_minimal ball_subset_closedBall isClosed_closedBall)
  have hdeg := degree_neg_one_of_attraction_on_closed_ball D flow hF.continuous hp.2.2.1 hδ2
    (fun x hx => hbasin x (hsub hx))
  have hcover (x : Vec) : x ∈ ({p} : Finset Vec) ↔ x ∈ V ∧ F x = 0 := by
    rw [Finset.mem_singleton]
    exact ⟨fun h => h.symm ▸ ⟨hpV, hp.2.1⟩, fun h => huniq x (subset_closure h.1) h.2⟩
  have hs := D.regular_sum V F {p} isOpen_ball hcompact hF hnz hcover
    (fun x hx => (Finset.mem_singleton.mp hx).symm ▸ hreg)
  rw [Finset.sum_singleton] at hs
  have hidx := hs.symm.trans hdeg
  by_contra! hn
  simp [index, not_lt_of_ge hn] at hidx

theorem regular_attractor_iff_det_neg (D : DegreeFacts) (existence : LocalFlowExistence)
    (lin : HurwitzLinearization) (p : Coeff21) (u : State) (hu : IsNondegeneratePosSS21 p u) :
    AsymptoticallyStableIn (physicalField p) orthant (coord u) ↔ detJ21 p u < 0 := by
  constructor
  · intro h
    have hF := (physicalField_smooth p).of_le (by simp : (1 : WithTop ℕ∞) ≤ ⊤)
    have hreg : detAt (physicalField p) (coord u) ≠ 0 := by
      simpa only [physicalField_detAt, fromCoords_coord] using hu.2
    simpa only [physicalField_detAt, fromCoords_coord] using
      det_neg_of_regular_attractor D existence orthant_open hF h hreg
  · exact attractor_of_det_neg lin p u hu.1

end ZeroOneCRNT.StabilityCeilingFlowIndex
