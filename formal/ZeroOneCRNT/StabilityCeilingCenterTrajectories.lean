module

public import ZeroOneCRNT.StabilityCeilingPhysicalCenter
public import ZeroOneCRNT.StabilityCeilingScalarInstability
public import Mathlib.Analysis.ODE.ExistUnique

set_option linter.style.header false

/-! Local trajectory uniqueness and transport for the center chart. -/

@[expose] public section

namespace ZeroOneCRNT.StabilityCeilingCenterTrajectories

open Filter Set Metric LowMixed StabilityCeilingDynamics StabilityCeilingCenter
  StabilityCeilingGraph StabilityCeilingPhysicalCenter StabilityCeilingResidual
  StabilityCeilingSingular StabilityCeilingScalarInstability
open scoped Topology

private theorem solutions_agree_near {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {γ η : ℝ → E} {x : E} {t : ℝ}
    (hγ : ForwardSolution F univ x γ) (hη : ForwardSolution F univ x η)
    (ht : 0 ≤ t) (he : γ t = η t) (hsmooth : ContDiffAt ℝ 1 F (γ t)) :
    ∀ᶠ s in 𝓝[Ici 0] t, γ s = η s := by
  obtain ⟨K, V, hV, hLip⟩ := hsmooth.exists_lipschitzOnWith
  have hγc : ContinuousOn γ (Ici 0) := fun s hs => (hγ.2.2 s hs).continuousWithinAt
  have hηc : ContinuousOn η (Ici 0) := fun s hs => (hη.2.2 s hs).continuousWithinAt
  have hnear : ∀ᶠ s in 𝓝[Ici 0] t, γ s ∈ V ∧ η s ∈ V :=
    ((hγc t ht).eventually hV).and ((hηc t ht).eventually (he ▸ hV))
  obtain ⟨U, hU, hUV⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hnear
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU
  let a := max 0 (t - r / 2)
  let b := t + r / 2
  have ha₀ : 0 ≤ a := le_max_left _ _
  have hat : a ≤ t := max_le ht (by linarith)
  have htb : t ≤ b := by dsimp [b]; linarith
  have hV' (s : ℝ) (hs : s ∈ Icc a b) : γ s ∈ V ∧ η s ∈ V := by
    have hs₀ : 0 ≤ s := ha₀.trans hs.1
    have hsU : s ∈ ball t r := by
      rw [mem_ball, Real.dist_eq, abs_lt]
      have hl := (le_max_right 0 (t - r / 2)).trans hs.1
      have hu := hs.2
      dsimp [b] at hu
      constructor <;> linarith
    exact hUV ⟨hrU hsU, hs₀⟩
  have hleft : EqOn γ η (Icc a t) := by
    apply ODE_solution_unique_of_mem_Icc_left (v := fun _ => F) (s := fun _ => V)
      (fun _ _ => hLip) (hγc.mono fun _ hs => ha₀.trans hs.1) _ _
      (hηc.mono fun _ hs => ha₀.trans hs.1) _ _ he
    · intro s hs
      exact ((hγ.2.2 s (ha₀.trans hs.1.le)).hasDerivAt
        (Ici_mem_nhds (ha₀.trans_lt hs.1))).hasDerivWithinAt
    · exact fun s hs => (hV' s ⟨hs.1.le, hs.2.trans htb⟩).1
    · intro s hs
      exact ((hη.2.2 s (ha₀.trans hs.1.le)).hasDerivAt
        (Ici_mem_nhds (ha₀.trans_lt hs.1))).hasDerivWithinAt
    · exact fun s hs => (hV' s ⟨hs.1.le, hs.2.trans htb⟩).2
  have hright : EqOn γ η (Icc t b) := by
    apply ODE_solution_unique_of_mem_Icc_right (v := fun _ => F) (s := fun _ => V)
      (fun _ _ => hLip) (hγc.mono fun _ hs => ht.trans hs.1) _ _
      (hηc.mono fun _ hs => ht.trans hs.1) _ _ he
    · intro s hs
      exact (hγ.2.2 s (ht.trans hs.1)).mono (Ici_subset_Ici.mpr (ht.trans hs.1))
    · exact fun s hs => (hV' s ⟨hat.trans hs.1, hs.2.le⟩).1
    · intro s hs
      exact (hη.2.2 s (ht.trans hs.1)).mono (Ici_subset_Ici.mpr (ht.trans hs.1))
    · exact fun s hs => (hV' s ⟨hat.trans hs.1, hs.2.le⟩).2
  apply mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
  refine ⟨ball t (r / 2), ball_mem_nhds _ (half_pos hr), ?_⟩
  intro s hs
  obtain ⟨hlo, hhi⟩ := abs_lt.mp (by simpa only [mem_ball, Real.dist_eq] using hs.1 :
    |s - t| < r / 2)
  have hsa : a ≤ s := max_le hs.2 (by linarith)
  have hsb : s ≤ b := by dsimp [b]; linarith
  rcases le_total s t with h | h
  · exact hleft ⟨hsa, h⟩
  · exact hright ⟨h, hsb⟩

private theorem forward_eq_on_smooth_path {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {γ η : ℝ → E} {x : E}
    (hγ : ForwardSolution F univ x γ) (hη : ForwardSolution F univ x η)
    (hsmooth : ∀ t ≥ 0, ContDiffAt ℝ 1 F (γ t)) : EqOn γ η (Ici 0) := by
  let T := Ici (0 : ℝ)
  have : PreconnectedSpace T :=
    isPreconnected_iff_preconnectedSpace.mp (ordConnected_Ici.isPreconnected)
  let Eeq := {t : T | γ t = η t}
  have hγc : ContinuousOn γ T := fun s hs => (hγ.2.2 s hs).continuousWithinAt
  have hηc : ContinuousOn η T := fun s hs => (hη.2.2 s hs).continuousWithinAt
  have hclosed : IsClosed Eeq :=
    isClosed_eq (continuousOn_iff_continuous_domRestrict.mp hγc)
      (continuousOn_iff_continuous_domRestrict.mp hηc)
  have hopen : IsOpen Eeq := isOpen_iff_mem_nhds.mpr fun t ht => by
    rw [nhds_subtype_eq_comap_nhdsWithin]
    exact ⟨{s | γ s = η s}, solutions_agree_near hγ hη t.2 ht (hsmooth t t.2),
      fun _ h => h⟩
  have hzero : (⟨0, le_rfl⟩ : T) ∈ Eeq := hγ.1.trans hη.1.symm
  have hfull := (show IsClopen Eeq from ⟨hclosed, hopen⟩).eq_univ ⟨_, hzero⟩
  intro t ht
  change (⟨t, ht⟩ : T) ∈ Eeq
  rw [hfull]
  exact mem_univ _

private theorem graphState_derivative {p : Coeff21} (g : PositiveGraph p) (z₀ : ℝ)
    {γ : ℝ → CenterState} {s : Set ℝ} {t : ℝ} (hz : z₀ + (γ t).1 ∈ g.domain)
    (hγ : HasDerivWithinAt γ (graphField g z₀ (γ t)) s t) :
    HasDerivWithinAt (graphState g z₀ ∘ γ) (physicalField p (graphState g z₀ (γ t))) s t := by
  let f := physicalField p (graphState g z₀ (γ t))
  let z := z₀ + (γ t).1
  have hZ : HasDerivWithinAt (fun t => z₀ + (γ t).1) (f 2) s t :=
    ((ContinuousLinearMap.fst ℝ ℝ Transverse).hasFDerivAt.comp_hasDerivWithinAt t hγ).const_add z₀
  have hU (i : Fin 2) :
      HasDerivWithinAt (fun t => (γ t).2 i) (f i.castSucc - f 2 * tangent g z i) s t := by
    exact (((ContinuousLinearMap.proj i).comp
      (ContinuousLinearMap.snd ℝ ℝ Transverse)).hasFDerivAt.comp_hasDerivWithinAt t hγ)
  apply hasDerivWithinAt_pi.mpr
  intro i
  fin_cases i
  · change HasDerivWithinAt (fun t => g.x (z₀ + (γ t).1) + (γ t).2 0) (f 0) s t
    have hx := ((g.x_analytic z hz).differentiableAt.hasDerivAt).comp_hasDerivWithinAt t hZ
    have h := hx.add (hU 0)
    have he : deriv g.x z * f 2 + (f (0 : Fin 2).castSucc - f 2 * tangent g z 0) = f 0 := by
      change deriv g.x z * f 2 + (f 0 - f 2 * deriv g.x z) = f 0
      ring
    simpa only [he, Function.comp_apply, Pi.add_def] using h
  · change HasDerivWithinAt (fun t => g.y (z₀ + (γ t).1) + (γ t).2 1) (f 1) s t
    have hy := ((g.y_analytic z hz).differentiableAt.hasDerivAt).comp_hasDerivWithinAt t hZ
    have h := hy.add (hU 1)
    have he : deriv g.y z * f 2 + (f (1 : Fin 2).castSucc - f 2 * tangent g z 1) = f 1 := by
      change deriv g.y z * f 2 + (f 1 - f 2 * deriv g.y z) = f 1
      ring
    simpa only [he, Function.comp_apply, Pi.add_def] using h
  · exact hZ

private theorem graphCoordinates_derivative {p : Coeff21} (g : PositiveGraph p) (z₀ : ℝ)
    {γ : ℝ → Vec} {s : Set ℝ} {t : ℝ} (hz : γ t 2 ∈ g.domain)
    (hγ : HasDerivWithinAt γ (physicalField p (γ t)) s t) :
    HasDerivWithinAt (graphCoordinates g z₀ ∘ γ) (graphField g z₀ (graphCoordinates g z₀ (γ t)))
      s t := by
  let f := physicalField p (γ t)
  have h2 := hasDerivWithinAt_pi.mp hγ (2 : Species)
  have h₁ : HasDerivWithinAt (fun s => γ s 2 - z₀) (f 2) s t := h2.sub_const z₀
  have h₂ : HasDerivWithinAt (fun s => (graphCoordinates g z₀ (γ s)).2)
      (fun i : Fin 2 => f i.castSucc - f 2 * tangent g (γ t 2) i) s t := by
    apply hasDerivWithinAt_pi.mpr
    intro i
    fin_cases i
    · change HasDerivWithinAt (fun s => γ s 0 - g.x (γ s 2))
        (f 0 - f 2 * deriv g.x (γ t 2)) s t
      have hx := ((g.x_analytic _ hz).differentiableAt.hasDerivAt).comp_hasDerivWithinAt t h2
      simpa only [Function.comp_apply, Pi.sub_def, mul_comm] using
        (hasDerivWithinAt_pi.mp hγ 0).sub hx
    · change HasDerivWithinAt (fun s => γ s 1 - g.y (γ s 2))
        (f 1 - f 2 * deriv g.y (γ t 2)) s t
      have hy := ((g.y_analytic _ hz).differentiableAt.hasDerivAt).comp_hasDerivWithinAt t h2
      simpa only [Function.comp_apply, Pi.sub_def, mul_comm] using
        (hasDerivWithinAt_pi.mp hγ 1).sub hy
  have h := h₁.prodMk h₂
  have he : graphField g z₀ (graphCoordinates g z₀ (γ t)) =
      (f 2, fun i : Fin 2 => f i.castSucc - f 2 * tangent g (γ t 2) i) := by
    simp only [graphField, graphState_graphCoordinates]
    rw [show z₀ + (graphCoordinates g z₀ (γ t)).1 = γ t 2 from add_sub_cancel _ _]
    rfl
  rw [he]
  exact h

private theorem chart_forward_to_physical {p : Coeff21} (g : PositiveGraph p) (z₀ : ℝ)
    (q : Transverse →L[ℝ] ℝ) {γ : ℝ → CenterState} {x : CenterState}
    (hγ : ForwardSolution (fun w => shearEquiv q (graphField g z₀ ((shearEquiv q).symm w)))
      univ x γ)
    (hstay : ∀ t ≥ 0, z₀ + ((shearEquiv q).symm (γ t)).1 ∈ g.domain) :
    ForwardSolution (physicalField p) univ (graphState g z₀ ((shearEquiv q).symm x))
      (graphState g z₀ ∘ (shearEquiv q).symm ∘ γ) := by
  refine ⟨by simp only [Function.comp_apply, hγ.1], mapsTo_univ _ _, ?_⟩
  intro t ht
  apply graphState_derivative g z₀ (hstay t ht)
  have h := (shearEquiv q).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt
    t (hγ.2.2 t ht)
  change HasDerivWithinAt ((shearEquiv q).symm ∘ γ)
    ((shearEquiv q).symm (shearEquiv q (graphField g z₀ ((shearEquiv q).symm (γ t)))))
    (Ici 0) t at h
  simpa only [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply] using h

private theorem physical_forward_to_chart {p : Coeff21} (g : PositiveGraph p) (z₀ : ℝ)
    (q : Transverse →L[ℝ] ℝ) {γ : ℝ → Vec} {x : Vec} {U : Set Vec}
    (hγ : ForwardSolution (physicalField p) U x γ)
    (hstay : ∀ t ≥ 0, γ t 2 ∈ g.domain) :
    ForwardSolution (fun w => shearEquiv q (graphField g z₀ ((shearEquiv q).symm w)))
      univ (shearEquiv q (graphCoordinates g z₀ x)) (shearEquiv q ∘ graphCoordinates g z₀ ∘ γ) := by
  refine ⟨by simp only [Function.comp_apply, hγ.1], mapsTo_univ _ _, ?_⟩
  intro t ht
  have h := (shearEquiv q).toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t
    (graphCoordinates_derivative g z₀ (hstay t ht) (hγ.2.2 t ht))
  change HasDerivWithinAt (shearEquiv q ∘ graphCoordinates g z₀ ∘ γ)
    (shearEquiv q (graphField g z₀ (graphCoordinates g z₀ (γ t)))) (Ici 0) t at h
  change HasDerivWithinAt (shearEquiv q ∘ graphCoordinates g z₀ ∘ γ)
    (shearEquiv q (graphField g z₀
      ((shearEquiv q).symm (shearEquiv q (graphCoordinates g z₀ (γ t)))))) (Ici 0) t
  rwa [ContinuousLinearEquiv.symm_apply_apply]

private theorem graphCoordinates_continuousAt {p : Coeff21} (g : PositiveGraph p) (z₀ : ℝ)
    {x : Vec} (hz : x 2 ∈ g.domain) : ContinuousAt (graphCoordinates g z₀) x := by
  have hx : ContinuousAt g.x (x 2) := (g.x_analytic _ hz).continuousAt
  have hy : ContinuousAt g.y (x 2) := (g.y_analytic _ hz).continuousAt
  have hc (i : Species) : ContinuousAt (fun x : Vec => x i) x :=
    (continuous_apply i).continuousAt
  have h₁ : ContinuousAt (fun x : Vec => x 2 - z₀) x := (hc 2).sub continuousAt_const
  have h₂ : ContinuousAt (fun x : Vec => (graphCoordinates g z₀ x).2) x := by
    apply continuousAt_pi.mpr
    intro i
    fin_cases i
    · change ContinuousAt (fun x : Vec => x 0 - g.x (x 2)) x
      have hh := ContinuousAt.comp (f := fun v : Vec => v 2) (x := x) hx (hc 2)
      exact (hc 0).sub hh
    · change ContinuousAt (fun x : Vec => x 1 - g.y (x 2)) x
      have hh := ContinuousAt.comp (f := fun v : Vec => v 2) (x := x) hy (hc 2)
      exact (hc 1).sub hh
  exact h₁.prodMk h₂

private theorem graphState_continuousAt_zero {p : Coeff21} (g : PositiveGraph p) {z₀ : ℝ}
    (hz : z₀ ∈ g.domain) : ContinuousAt (graphState g z₀) 0 := by
  apply continuousAt_pi.mpr
  intro i
  have hx : ContinuousAt g.x (z₀ + (0 : CenterState).1) := by
    simpa using (g.x_analytic _ hz).continuousAt
  have hy : ContinuousAt g.y (z₀ + (0 : CenterState).1) := by
    simpa using (g.y_analytic _ hz).continuousAt
  fin_cases i
  · change ContinuousAt (fun w : CenterState => g.x (z₀ + w.1) + w.2 0) 0
    fun_prop
  · change ContinuousAt (fun w : CenterState => g.y (z₀ + w.1) + w.2 1) 0
    fun_prop
  · change ContinuousAt (fun w : CenterState => z₀ + w.1) 0
    fun_prop

/-- Lyapunov stability in the positive physical domain implies stability in
the local sheared chart. The transported solutions stay in the chart domain. -/
theorem graphChart_lyapunovStable_of_physical {p : Coeff21} (g : PositiveGraph p) {z₀ : ℝ}
    (hz : z₀ ∈ g.domain) (q : Transverse →L[ℝ] ℝ)
    (h : LyapunovStableIn (physicalField p) orthant (graphState g z₀ 0)) :
    LyapunovStableIn
      (fun w => shearEquiv q (graphField g z₀ ((shearEquiv q).symm w))) univ 0 := by
  let S := shearEquiv q
  let x₀ := graphState g z₀ 0
  let H := graphState g z₀ ∘ S.symm
  let K := S ∘ graphCoordinates g z₀
  have hH₀ : H 0 = x₀ := by simp [H, x₀]
  have hK₀ : K x₀ = 0 := by simp [K, x₀, graphCoordinates_graphState]
  have hH : ContinuousAt H 0 := (graphState_continuousAt_zero g hz).comp_of_eq
    S.symm.continuous.continuousAt (S.symm.map_zero)
  have hK : ContinuousAt K x₀ := S.continuous.continuousAt.comp
    (graphCoordinates_continuousAt g z₀ (by simpa [x₀, graphState, coord] using hz))
  have he : ∀ w, K (H w) = w := by
    intro w
    simp [K, H, graphCoordinates_graphState]
  intro ε hε
  have hloc : {x | x 2 ∈ g.domain ∧ K x ∈ ball 0 ε} ∈ 𝓝 x₀ := by
    have hcoord : Tendsto (fun x : Vec => x 2) (𝓝 x₀) (𝓝 z₀) := by
      simpa [x₀, graphState, coord] using (continuous_apply (2 : Species)).continuousAt.tendsto
        (x := x₀)
    have htK : Tendsto K (𝓝 x₀) (𝓝 (0 : CenterState)) := by
      simpa only [hK₀] using hK.tendsto
    have hk : ∀ᶠ x in 𝓝 x₀, K x ∈ ball 0 ε := htK.eventually (ball_mem_nhds _ hε)
    exact (hcoord.eventually (g.domain_open.mem_nhds hz)).and hk
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.mp hloc
  obtain ⟨δ, hδ, hδsol⟩ := h r hr
  have hstart : {w | H w ∈ ball x₀ δ} ∈ 𝓝 (0 : CenterState) :=
    hH.tendsto.eventually (hH₀.symm ▸ ball_mem_nhds x₀ hδ)
  obtain ⟨d, hd, hdV⟩ := Metric.mem_nhds_iff.mp hstart
  refine ⟨d, hd, fun w hw => ?_⟩
  obtain ⟨γ, hγ, hγr⟩ := hδsol (H w) (hdV hw)
  have hout := physical_forward_to_chart g z₀ q hγ (fun t ht => (hrV (hγr ht)).1)
  change ForwardSolution _ univ (K (H w)) (K ∘ γ) at hout
  rw [he] at hout
  exact ⟨K ∘ γ, hout, fun _ ht => (hrV (hγr ht)).2⟩

/-- A sheared graph-chart attractor is an attractor of the physical field
in the positive orthant. Local uniqueness lets the attracting solution be
chosen to stay in the chart for its entire forward trajectory. -/
theorem physical_attractor_of_graphChart_attractor {p : Coeff21} (g : PositiveGraph p)
    {z₀ : ℝ} (hz : z₀ ∈ g.domain) (hzero : residual g z₀ = 0)
    (q : Transverse →L[ℝ] ℝ)
    (h : AsymptoticallyStableIn
      (fun w => shearEquiv q (graphField g z₀ ((shearEquiv q).symm w))) univ 0) :
    AsymptoticallyStableIn (physicalField p) orthant (graphState g z₀ 0) := by
  let S := shearEquiv q
  let G := fun w => S (graphField g z₀ (S.symm w))
  let x₀ := graphState g z₀ 0
  let H := graphState g z₀ ∘ S.symm
  let K := S ∘ graphCoordinates g z₀
  let V := {w : CenterState | z₀ + (S.symm w).1 ∈ g.domain ∧ H w ∈ orthant}
  have hH₀ : H 0 = x₀ := by simp [H, x₀]
  have hK₀ : K x₀ = 0 := by simp [K, x₀, graphCoordinates_graphState]
  have hH : ContinuousAt H 0 := (graphState_continuousAt_zero g hz).comp_of_eq
    S.symm.continuous.continuousAt (S.symm.map_zero)
  have hK : ContinuousAt K x₀ := S.continuous.continuousAt.comp
    (graphCoordinates_continuousAt g z₀ (by simpa [x₀, graphState, coord] using hz))
  have he : ∀ x, H (K x) = x := by
    intro x
    simp [K, H, graphState_graphCoordinates]
  obtain ⟨hz₀, hx, hy⟩ := g.positive_of_mem z₀ hz
  have hx₀ : x₀ = coord (g.x z₀, g.y z₀, z₀) := by simp [x₀, graphState]
  have hpos : x₀ ∈ orthant := hx₀ ▸ (positive_iff_coord _).mp ⟨hx, hy, hz₀⟩
  have hpair := (g.positive_pair_iff z₀ (g.x z₀) (g.y z₀)).mpr ⟨hz, rfl, rfl⟩
  have hfield : physicalField p x₀ = 0 := by
    rw [hx₀, physicalField, fromCoords_coord]
    funext i
    fin_cases i
    · exact hpair.2.2.2.1
    · exact hpair.2.2.2.2
    · exact hzero
  have hV : ∀ᶠ w in 𝓝 (0 : CenterState), w ∈ V := by
    have hd : Tendsto (fun w : CenterState => z₀ + (S.symm w).1) (𝓝 0) (𝓝 z₀) := by
      have hc : Continuous (fun w : CenterState => z₀ + (S.symm w).1) :=
        continuous_const.add (continuous_fst.comp S.symm.continuous)
      simpa using hc.continuousAt.tendsto (x := (0 : CenterState))
    exact (hd.eventually (g.domain_open.mem_nhds hz)).and
      (hH.tendsto.eventually (hH₀.symm ▸ orthant_open.mem_nhds hpos))
  have hmap {γ : ℝ → CenterState} {x : Vec} (hγ : ForwardSolution G univ (K x) γ)
      (hγV : MapsTo γ (Ici 0) V) : ForwardSolution (physicalField p) orthant x (H ∘ γ) := by
    have hf := chart_forward_to_physical g z₀ q hγ (fun t ht => (hγV ht).1)
    change ForwardSolution _ univ (H (K x)) (H ∘ γ) at hf
    rw [he] at hf
    exact ⟨hf.1, fun _ ht => (hγV ht).2, hf.2.2⟩
  have hStart {d : ℝ} (hd : 0 < d) :
      ∀ᶠ x in 𝓝 x₀, K x ∈ ball 0 d := by
    have htK : Tendsto K (𝓝 x₀) (𝓝 (0 : CenterState)) := by
      simpa only [hK₀] using hK.tendsto
    exact htK.eventually (ball_mem_nhds _ hd)
  refine ⟨hpos, hfield, ?_, ?_⟩
  · intro ε hε
    have htH : Tendsto H (𝓝 (0 : CenterState)) (𝓝 x₀) := by
      simpa only [hH₀] using hH.tendsto
    have hloc := hV.and (htH.eventually (ball_mem_nhds _ hε))
    obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.mp hloc
    obtain ⟨δ, hδ, hδsol⟩ := h.2.2.1 r hr
    obtain ⟨d, hd, hdV⟩ := Metric.mem_nhds_iff.mp (hStart hδ)
    refine ⟨d, hd, fun x hx => ?_⟩
    obtain ⟨γ, hγ, hγr⟩ := hδsol (K x) (hdV hx)
    exact ⟨H ∘ γ, hmap hγ (fun _ ht => (hrV (hγr ht)).1), fun _ ht => (hrV (hγr ht)).2⟩
  · obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.mp hV
    obtain ⟨δ, hδ, hδsol⟩ := h.2.2.1 r hr
    obtain ⟨d, hd, hdsol⟩ := h.2.2.2
    obtain ⟨e, he₀, heV⟩ := Metric.mem_nhds_iff.mp ((hStart hδ).and (hStart hd))
    refine ⟨e, he₀, fun x hx => ?_⟩
    obtain ⟨γ, hγ, hγr⟩ := hδsol (K x) (heV hx).1
    obtain ⟨η, hη, hηlim⟩ := hdsol (K x) (heV hx).2
    have hγV : MapsTo γ (Ici 0) V := fun _ ht => hrV (hγr ht)
    have hlocal (t : ℝ) (ht : 0 ≤ t) : ContDiffAt ℝ 1 G (γ t) := by
      have hw := graphField_contDiffAt g z₀ (hγV ht).1 (n := 1)
      exact S.toContinuousLinearMap.contDiff.contDiffAt.comp (γ t)
        (hw.comp (γ t) S.symm.toContinuousLinearMap.contDiff.contDiffAt)
    have heq := forward_eq_on_smooth_path hγ hη hlocal
    have hlim : Tendsto γ atTop (𝓝 0) := hηlim.congr'
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => (heq ht).symm)
    refine ⟨H ∘ γ, hmap hγ hγV, ?_⟩
    change Tendsto (H ∘ γ) atTop (𝓝 x₀)
    simpa only [hH₀] using hH.tendsto.comp hlim

/-- A singular positive graph equilibrium with stable transverse directions
is locally asymptotically stable in the physical system exactly when its
nonzero residual term is odd and negative. -/
theorem physical_singular_attractor_iff_downward_crossing
    (existence : CenterManifoldExistence) (transfer : CenterManifoldReduction)
    (phase : ScalarPhaseLine) {p : Coeff21} (g : PositiveGraph p) {z₀ : ℝ}
    (hz : z₀ ∈ g.domain) (hzero : residual g z₀ = 0) (hderiv : deriv (residual g) z₀ = 0)
    (hloss : ∀ i, 0 < negativeSum p (g.x z₀, g.y z₀, z₀) i)
    {m : ℕ} {a : ℝ} (ha : a ≠ 0) (hg : LeadingOrder (fun t => residual g (z₀ + t)) m a) :
    AsymptoticallyStableIn (physicalField p) orthant (graphState g z₀ 0) ↔ Odd m ∧ a < 0 := by
  constructor
  · intro hst
    by_contra hbad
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
    have hcne : a * L.det / M.det ≠ 0 := div_ne_zero (mul_ne_zero ha hL.ne') hM.ne'
    have hcBad : ¬ (Odd m ∧ a * L.det / M.det < 0) := by
      rintro ⟨hm, hneg⟩
      have han : a < 0 := by
        by_contra! hn'
        exact (not_lt_of_ge (div_nonneg (mul_nonneg hn' hL.le) hM.le)) hneg
      exact hbad ⟨hm, han⟩
    have hscalar := not_lyapunovStable_of_noninward_order hc hcne hlead hcBad
    have hGunst := (transfer G M 2 h (by norm_num) hG hlinear hgraph).2 hscalar
    exact hGunst (graphChart_lyapunovStable_of_physical g hz q hst.2.2.1)
  · rintro ⟨hm, han⟩
    obtain ⟨q, hq⟩ := graphChart_attractor_of_downward_crossing existence transfer phase
      g hz hzero hderiv hloss hg hm han
    exact physical_attractor_of_graphChart_attractor g hz hzero q hq

end ZeroOneCRNT.StabilityCeilingCenterTrajectories
