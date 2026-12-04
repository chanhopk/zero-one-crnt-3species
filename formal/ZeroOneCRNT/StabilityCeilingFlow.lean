module

public import ZeroOneCRNT.StabilityCeilingDegree

set_option linter.style.header false

/-! Compact attraction and the absence of periodic boundary points. -/

@[expose] public section

namespace ZeroOneCRNT.StabilityCeilingFlow

open Filter Set Metric LowMixed StabilityCeilingDynamics
open scoped Topology NNReal

/-- A maximal autonomous local flow restricted to its open time-state domain. -/
structure LocalFlow (F : Vec → Vec) (U : Set Vec) where
  domain : Set (ℝ × Vec)
  value : ℝ × Vec → Vec
  isOpen_domain : IsOpen domain
  continuousOn_value : ContinuousOn value domain
  initial : ∀ x ∈ U, (0, x) ∈ domain ∧ value (0, x) = x
  hasDerivAt_solution : ∀ t x, (t, x) ∈ domain →
    HasDerivAt (fun s => value (s, x)) (F (value (t, x))) t
  shift : ∀ s t x, (s, x) ∈ domain → (t, value (s, x)) ∈ domain →
    (s + t, x) ∈ domain ∧ value (s + t, x) = value (t, value (s, x))
  agrees_forward : ∀ x γ, ForwardSolution F U x γ → ∀ t ≥ 0,
    (t, x) ∈ domain ∧ value (t, x) = γ t

/-- Teschl, *Ordinary Differential Equations and Dynamical Systems*, Theorem 6.1:
existence, uniqueness, maximality, and continuous dependence of the local
autonomous flow, restricted here to `C¹` fields in real dimension three. -/
def LocalFlowExistence : Prop :=
  ∀ (F : Vec → Vec) (U : Set Vec), ContDiff ℝ 1 F → IsOpen U → Nonempty (LocalFlow F U)

/-- Stability upgrades pointwise attraction on a compact set to simultaneous
entry in any fixed ball around the attracting point. -/
theorem exists_trapping_time {F : Vec → Vec} {U K : Set Vec} (flow : LocalFlow F U)
    {p : Vec} (hstable : LyapunovStableIn F U p) (hK : IsCompact K)
    (hbasin : ∀ x ∈ K, ∃ γ, ForwardSolution F U x γ ∧ Tendsto γ atTop (𝓝 p))
    {r : ℝ} (hr : 0 < r) : ∃ T > 0, ∀ x ∈ K, flow.value (T, x) ∈ ball p r := by
  classical
  obtain ⟨δ, hδ, hstay⟩ := hstable r hr
  let enter (t : ℝ≥0) := {x : Vec | ((t : ℝ), x) ∈ flow.domain ∧
    flow.value ((t : ℝ), x) ∈ ball p δ}
  have hopen (t : ℝ≥0) : IsOpen (enter t) := by
    have hO := flow.continuousOn_value.isOpen_inter_preimage flow.isOpen_domain
      (isOpen_ball (x := p) (ε := δ))
    exact hO.preimage (continuous_const.prodMk continuous_id)
  have hcover : K ⊆ ⋃ t, enter t := by
    intro x hx
    obtain ⟨γ, hγ, hlim⟩ := hbasin x hx
    have hev := hlim.eventually (ball_mem_nhds p hδ)
    obtain ⟨t, ht⟩ := eventually_atTop.mp hev
    let t' : ℝ≥0 := ⟨max 0 t, le_max_left _ _⟩
    obtain ⟨hd, he⟩ := flow.agrees_forward x γ hγ t' t'.2
    refine mem_iUnion.mpr ⟨t', hd, ?_⟩
    rw [he]
    exact ht _ (le_max_right _ _)
  obtain ⟨ts, hts⟩ := hK.elim_finite_subcover enter hopen hcover
  let T : ℝ := ((ts.sup id : ℝ≥0) : ℝ) + 1
  refine ⟨T, add_pos_of_nonneg_of_pos (NNReal.coe_nonneg _) zero_lt_one, ?_⟩
  intro x hx
  obtain ⟨t, ht, henter⟩ := mem_iUnion₂.mp (hts hx)
  have htT : (t : ℝ) ≤ T := by
    have hle : t ≤ ts.sup id := Finset.le_sup (f := id) ht
    have hle' : (t : ℝ) ≤ ((ts.sup id : ℝ≥0) : ℝ) := hle
    exact hle'.trans (le_add_of_nonneg_right zero_le_one)
  have hd : ((t : ℝ), x) ∈ flow.domain := henter.1
  let y := flow.value ((t : ℝ), x)
  obtain ⟨γ, hγ, hγV⟩ := hstay y henter.2
  obtain ⟨hm, he⟩ := flow.agrees_forward y γ hγ (T - t) (sub_nonneg.mpr htT)
  have hs := (flow.shift t (T - t) x hd hm).2
  rw [show (t : ℝ) + (T - t) = T by ring, he] at hs
  exact hs.symm ▸ hγV (sub_nonneg.mpr htT)

/-- A trajectory converging to `p` cannot return to a different starting point
at any strictly positive time. -/
theorem flow_ne_initial_of_convergence {F : Vec → Vec} {U : Set Vec} (flow : LocalFlow F U)
    {x p : Vec} {γ : ℝ → Vec} (hγ : ForwardSolution F U x γ) (hlim : Tendsto γ atTop (𝓝 p))
    (hxp : x ≠ p) {t : ℝ} (ht : 0 < t) : flow.value (t, x) ≠ x := by
  intro hfix
  have hper (n : ℕ) : flow.value ((n : ℝ) * t, x) = x := by
    induction n with
    | zero => simpa using (flow.agrees_forward x γ hγ 0 le_rfl).2.trans hγ.1
    | succ n ih =>
      have hd := (flow.agrees_forward x γ hγ ((n : ℝ) * t) (mul_nonneg (by simp) ht.le)).1
      have hn := (flow.agrees_forward x γ hγ t ht.le).1
      have hshift := (flow.shift ((n : ℝ) * t) t x hd (by simpa only [ih] using hn)).2
      rw [ih, hfix, ← add_one_mul] at hshift
      simpa only [Nat.cast_succ] using hshift
  have hconstant (n : ℕ) : γ ((n : ℝ) * t) = x :=
    (flow.agrees_forward x γ hγ _ (mul_nonneg (by simp) ht.le)).2.symm.trans (hper n)
  have hinf : Tendsto (fun n : ℕ => (n : ℝ) * t) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const ht
  have hp : Tendsto (fun _ : ℕ => x) atTop (𝓝 p) := (hlim.comp hinf).congr hconstant
  exact hxp (tendsto_nhds_unique tendsto_const_nhds hp)

end ZeroOneCRNT.StabilityCeilingFlow
