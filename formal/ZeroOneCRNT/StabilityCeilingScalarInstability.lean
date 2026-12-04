module

public import ZeroOneCRNT.StabilityCeilingSingular
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

set_option linter.style.header false

/-! One-sided repulsion rules out Lyapunov stability for a scalar field. -/

@[expose] public section

namespace ZeroOneCRNT.StabilityCeilingScalarInstability

open Filter Set Metric StabilityCeilingDynamics StabilityCeilingSingular
open scoped Topology

private theorem trajectory_cannot_drop_below {g γ : ℝ → ℝ} {x R : ℝ}
    (hx : 0 < x) (hR : ∀ t ≥ 0, γ t < R)
    (hpos : ∀ y ∈ Ioo 0 R, 0 < g y) (hγ : ForwardSolution g univ x γ) :
    ∀ t ≥ 0, x / 2 ≤ γ t := by
  intro t ht
  by_contra! hdrop
  have hcont : ContinuousOn γ (Ici 0) :=
    fun t ht => (hγ.2.2 t ht).continuousWithinAt
  let K := Icc 0 t ∩ γ ⁻¹' {x / 2}
  have hcc : ContinuousOn γ (Icc 0 t) := hcont.mono Icc_subset_Ici_self
  have hcompact : IsCompact K := by
    let S := Icc (0 : ℝ) t
    let T := {y : S | γ y = x / 2}
    have : CompactSpace S := isCompact_iff_compactSpace.mp isCompact_Icc
    have hT : IsClosed T :=
      isClosed_eq (continuousOn_iff_continuous_domRestrict.mp hcc) continuous_const
    have hEq : Subtype.val '' T = K := by
      ext y
      simp [K, S, T, and_comm]
    exact hEq ▸ hT.isCompact.image continuous_subtype_val
  have hK : K.Nonempty := by
    have hmem : x / 2 ∈ Icc (γ t) (γ 0) := ⟨hdrop.le, by rw [hγ.1]; linarith⟩
    obtain ⟨s, hs, hse⟩ := intermediate_value_Icc' ht hcc hmem
    exact ⟨s, hs, hse⟩
  obtain ⟨s, hs, hmin⟩ := hcompact.exists_isMinOn hK continuous_id.continuousOn
  have hs₀ : 0 ≤ s := hs.1.1
  have hse : γ s = x / 2 := hs.2
  have hge (u : ℝ) (hu : u ∈ Icc 0 s) : x / 2 ≤ γ u := by
    by_contra! hdrop'
    have hmem : x / 2 ∈ Icc (γ u) (γ 0) := ⟨hdrop'.le, by rw [hγ.1]; linarith⟩
    obtain ⟨y, hy, hye⟩ := intermediate_value_Icc' hu.1 (hcont.mono Icc_subset_Ici_self) hmem
    have hys : y < s := by
      apply lt_of_le_of_ne (hy.2.trans hu.2)
      intro he
      have heq : γ u = x / 2 := by
        rw [show u = s from le_antisymm hu.2 (he ▸ hy.2), hse]
      exact hdrop'.ne heq
    exact hys.not_ge (hmin ⟨⟨hy.1, hys.le.trans hs.1.2⟩, hye⟩)
  have hmono : MonotoneOn γ (Icc 0 s) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (hcont.mono Icc_subset_Ici_self)
    · intro y hy
      exact (hγ.2.2 y (Icc_subset_Ici_self (interior_subset hy))).mono
        (interior_subset.trans Icc_subset_Ici_self)
    · intro y hy
      have hy' : y ∈ Icc 0 s := interior_subset hy
      exact (hpos _ ⟨(half_pos hx).trans_le (hge y hy'), hR y hy'.1⟩).le
  have h := hmono (left_mem_Icc.mpr hs₀) (right_mem_Icc.mpr hs₀) hs₀
  rw [hγ.1, hse] at h
  linarith

/-- A scalar field strictly positive to the right of zero repels all
sufficiently small positive initial states from a fixed small ball. -/
theorem not_lyapunovStable_of_positive_right {g : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hc : ContinuousOn g (Icc 0 R)) (hpos : ∀ y ∈ Ioo 0 R, 0 < g y) :
    ¬ LyapunovStableIn g univ 0 := by
  intro hstable
  let ρ := R / 2
  have hρ : 0 < ρ := half_pos hR
  have hρR : ρ < R := half_lt_self hR
  obtain ⟨δ, hδ, hs⟩ := hstable ρ hρ
  let x := min δ ρ / 2
  have hx : 0 < x := half_pos (lt_min hδ hρ)
  have hxδ : x < δ := (half_lt_self (lt_min hδ hρ)).trans_le (min_le_left _ _)
  have hxρ : x < ρ := (half_lt_self (lt_min hδ hρ)).trans_le (min_le_right _ _)
  obtain ⟨γ, hγ, hball⟩ := hs x (by simpa [mem_ball, Real.dist_eq, abs_of_pos hx] using hxδ)
  have hb t (ht : 0 ≤ t) : γ t < ρ := by
    have h := hball ht
    rw [mem_ball, Real.dist_eq, sub_zero] at h
    exact (le_abs_self (γ t)).trans_lt h
  have hmin := trajectory_cannot_drop_below hx (fun t ht => (hb t ht).trans hρR) hpos hγ
  obtain ⟨y, hy, hgy⟩ := (isCompact_Icc (a := x / 2) (b := ρ)).exists_isMinOn
    ⟨x, by constructor <;> linarith [hxρ]⟩
    (hc.mono (Icc_subset_Icc (half_pos hx).le hρR.le))
  have hgy₀ : 0 < g y := hpos y ⟨(half_pos hx).trans_le hy.1, hy.2.trans_lt hρR⟩
  have hsmall : ∀ t ∈ Ici (0 : ℝ), g y ≤ g (γ t) := fun t ht =>
    hgy ⟨hmin t ht, (hb t ht).le⟩
  have hγc : ContinuousOn γ (Ici 0) := fun t ht => (hγ.2.2 t ht).continuousWithinAt
  have hcont : ContinuousOn (fun t => γ t - g y * t) (Ici 0) :=
    hγc.sub (continuous_const.mul continuous_id).continuousOn
  have hmono : MonotoneOn (fun t => γ t - g y * t) (Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _) hcont
    · intro t ht
      exact ((hγ.2.2 t (interior_subset ht)).sub (hasDerivAt_const_mul (g y)).hasDerivWithinAt)
        |>.mono interior_subset
    · exact fun t ht => sub_nonneg.mpr (hsmall t (interior_subset ht))
  let t := ρ / g y
  have ht : 0 ≤ t := div_nonneg hρ.le hgy₀.le
  have hl := hmono (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht
  have he : g y * t = ρ := mul_div_cancel₀ _ hgy₀.ne'
  change γ 0 - g y * 0 ≤ γ t - g y * t at hl
  rw [hγ.1, mul_zero, sub_zero, he] at hl
  linarith only [hl, hb t ht, hx]

private theorem stable_reflect {g : ℝ → ℝ} (h : LyapunovStableIn g univ 0) :
    LyapunovStableIn (fun z => -g (-z)) univ 0 := by
  intro ε hε
  obtain ⟨δ, hδ, hs⟩ := h ε hε
  refine ⟨δ, hδ, fun x hx => ?_⟩
  have hx' : -x ∈ ball 0 δ := by
    simpa only [mem_ball, Real.dist_eq, sub_zero, abs_neg] using hx
  obtain ⟨γ, hγ, hball⟩ := hs (-x) hx'
  refine ⟨fun t => -γ t, ⟨by change -γ 0 = x; rw [hγ.1, neg_neg], mapsTo_univ _ _, ?_⟩, ?_⟩
  · intro t ht
    simpa only [neg_neg, Pi.neg_def] using (hγ.2.2 t ht).neg
  · intro t ht
    simpa only [mem_ball, Real.dist_eq, sub_zero, abs_neg] using hball ht

private theorem unstable_of_eventually_pos {g : ℝ → ℝ} (hc : ContDiffAt ℝ 1 g 0)
    (hpos : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < g s) : ¬ LyapunovStableIn g univ 0 := by
  obtain ⟨U, hU, hposU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hpos
  obtain ⟨r, hr, hUr⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨d, hd, hcd⟩ := Metric.mem_nhds_iff.mp (hc.eventually (by simp))
  let R := min r d / 2
  have hR : 0 < R := half_pos (lt_min hr hd)
  have hRr : R < r := (half_lt_self (lt_min hr hd)).trans_le (min_le_left _ _)
  have hRd : R < d := (half_lt_self (lt_min hr hd)).trans_le (min_le_right _ _)
  apply not_lyapunovStable_of_positive_right hR
  · intro y hy
    have hy' : y ∈ ball (0 : ℝ) d := by
      simpa [mem_ball, Real.dist_eq, abs_of_nonneg hy.1] using hy.2.trans_lt hRd
    have h : ContDiffAt ℝ 1 g y := hcd hy'
    exact h.continuousAt.continuousWithinAt
  · intro y hy
    have hy' : y ∈ ball (0 : ℝ) r := by
      simpa [mem_ball, Real.dist_eq, abs_of_pos hy.1] using hy.2.trans hRr
    exact hposU ⟨hUr hy', hy.1⟩

/-- For a nonzero finite-order scalar term, all sign and parity combinations
except an odd negative coefficient are Lyapunov unstable. -/
theorem not_lyapunovStable_of_noninward_order {g : ℝ → ℝ} {m : ℕ} {a : ℝ}
    (hc : ContDiffAt ℝ 1 g 0) (ha : a ≠ 0) (h : LeadingOrder g m a)
    (hbad : ¬ (Odd m ∧ a < 0)) : ¬ LyapunovStableIn g univ 0 := by
  have hsign := leadingOrder_eventually_sign ha h
  rcases lt_or_gt_of_ne ha with ha' | ha'
  · have hm : Even m := (Nat.even_or_odd m).resolve_right fun ho => hbad ⟨ho, ha'⟩
    have hneg : Tendsto (fun t : ℝ => -t) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_, ?_⟩
      · have ht : ContinuousAt (fun t : ℝ => -t) 0 := by fun_prop
        simpa only [neg_zero] using ht.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact neg_ne_zero.mpr (show 0 < t from ht).ne'
    have hr : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < -g (-t) := by
      filter_upwards [hneg.eventually hsign, self_mem_nhdsWithin] with t ht htp
      rw [neg_pos]
      apply ht.2.mpr
      rw [hm.neg_pow]
      exact mul_neg_of_neg_of_pos ha' (pow_pos (show 0 < t from htp) _)
    have hc' : ContDiffAt ℝ 1 (fun t => -g (-t)) 0 := by
      have hcn : ContDiffAt ℝ 1 g (-0) := by simpa only [neg_zero] using hc
      fun_prop
    exact fun hs => unstable_of_eventually_pos hc' hr (stable_reflect hs)
  · apply unstable_of_eventually_pos hc
    have hsub : Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun t ht => by
      change t ≠ 0
      exact (show 0 < t from ht).ne'
    filter_upwards [hsign.filter_mono (nhdsWithin_mono _ hsub), self_mem_nhdsWithin] with t ht htp
    exact ht.1.mpr (mul_pos ha' (pow_pos (show 0 < t from htp) _))

end ZeroOneCRNT.StabilityCeilingScalarInstability
