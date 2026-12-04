module

public import ZeroOneCRNT.StabilityCeilingCenter
public import ZeroOneCRNT.StabilityCeilingMultiplicity
public import Mathlib.Topology.Instances.Matrix

set_option linter.style.header false

/-! Leading coefficients from the center-graph invariance equation. -/

@[expose] public section

namespace ZeroOneCRNT.StabilityCeilingCenterTransfer

open Filter Set StabilityCeilingCenter StabilityCeilingDynamics StabilityCeilingSingular
open scoped Topology Matrix

private theorem leading_order_comp_tangent {g ξ : ℝ → ℝ} {m : ℕ} {a : ℝ}
    (hg : LeadingOrder g m a) (hξ₀ : ξ 0 = 0) (hξ : HasDerivAt ξ 1 0) :
    LeadingOrder (g ∘ ξ) m a := by
  have hs : Tendsto (fun s => ξ s / s) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
    have he : slope ξ 0 = fun s => ξ s / s := by
      funext s
      rw [slope_def_field, hξ₀, sub_zero, sub_zero]
    rw [← he]
    exact hξ.tendsto_slope
  have hξne : ∀ᶠ s in 𝓝[≠] (0 : ℝ), ξ s ≠ 0 := by
    filter_upwards [hs.eventually (Ioi_mem_nhds zero_lt_one)] with s hs
    exact fun h => by simp [h] at hs
  have hξ' : Tendsto ξ (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa only [hξ₀] using hξ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, hξne⟩
  have hh := (hg.comp hξ').mul (hs.pow m)
  rw [one_pow, mul_one] at hh
  apply hh.congr'
  filter_upwards [hξne, self_mem_nhdsWithin] with s hu hs
  have hsp : s ≠ 0 := hs
  simp only [Function.comp_apply, div_pow]
  field_simp

private theorem leading_order_of_eventual_product {g f d : ℝ → ℝ} {m : ℕ} {a k : ℝ}
    (hg : LeadingOrder g m a) (hd : Tendsto d (𝓝 (0 : ℝ)) (𝓝 k)) (hk : k ≠ 0)
    (he : ∀ᶠ s in 𝓝 (0 : ℝ), d s * f s = g s) : LeadingOrder f m (a / k) := by
  have hd' : Tendsto d (𝓝[≠] (0 : ℝ)) (𝓝 k) := hd.mono_left nhdsWithin_le_nhds
  have hne : ∀ᶠ s in 𝓝 (0 : ℝ), d s ≠ 0 := hd.eventually_ne hk
  apply (hg.div hd' hk).congr'
  filter_upwards [(he.and hne).filter_mono nhdsWithin_le_nhds] with s hs
  change (g s / s ^ m) / d s = f s / s ^ m
  rw [div_right_comm, ← hs.1, mul_div_cancel_left₀ _ hs.2]

private theorem rank_one_ratio (L M : Matrix (Fin 2) (Fin 2) ℝ) (v b : Transverse)
    (hL : L.det ≠ 0) (hM : ∀ i j, M i j = L i j - v i * b j) :
    1 - b ⬝ᵥ (L⁻¹ *ᵥ v) = M.det / L.det := by
  have hh : L *ᵥ (L⁻¹ *ᵥ (-v)) = (1 : ℝ) • (-v) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv L (isUnit_iff_ne_zero.mpr hL),
      Matrix.one_mulVec, one_smul]
  have h := center_coefficient_mul_det M L (-v) b (L⁻¹ *ᵥ (-v)) 1
    (fun i j => by simp [hM, sub_eq_add_neg]) hh
  rw [Matrix.mulVec_neg, dotProduct_neg, ← sub_eq_add_neg, one_mul] at h
  exact (eq_div_iff hL).mpr h

/-- In the physical graph coordinates write `ξ̇ = g + b⋅u` and
`u̇ = A u − v ξ̇`. An invariant center graph for the sheared field has
the leading coefficient of `g` multiplied by `det L / det M`.
The proof solves the invariance equation pointwise using the invertible
implicit block `A`. It needs a continuous first derivative of the
center graph and allows any finite residual order. -/
theorem center_leading_order_of_invariance
    (F : CenterState → CenterState) (q : Transverse →L[ℝ] ℝ)
    (g : ℝ → ℝ) (A : CenterState → Matrix (Fin 2) (Fin 2) ℝ)
    (b : CenterState → Transverse) (v : ℝ → Transverse)
    (hA : ContinuousAt A 0) (hb : ContinuousAt b 0) (hv : ContinuousAt v 0)
    (hF : ∀ᶠ u in 𝓝 (0 : CenterState),
      F u = (g u.1 + b u ⬝ᵥ u.2, A u *ᵥ u.2 - (g u.1 + b u ⬝ᵥ u.2) • v u.1))
    (L M : Matrix (Fin 2) (Fin 2) ℝ) (hL : A 0 = L)
    (hM : ∀ i j, M i j = L i j - v 0 i * b 0 j)
    (hdetL : 0 < L.det) (hdetM : 0 < M.det)
    (h : ℝ → Transverse)
    (hgraph : CenterGraph (fun u => shearEquiv q (F ((shearEquiv q).symm u))) 2 h)
    {m : ℕ} {a : ℝ} (hg : LeadingOrder g m a) :
    LeadingOrder (fun s => (shearEquiv q (F ((shearEquiv q).symm (s, h s)))).1)
      m (a * L.det / M.det) := by
  obtain ⟨hsmooth, h0, h'0, hinv⟩ := hgraph
  let ξ : ℝ → ℝ := fun s => s + q (h s)
  let w : ℝ → CenterState := fun s => (ξ s, h s)
  let K : ℝ → ℝ := fun s => 1 + q (deriv h s)
  let reduced := fun s => (shearEquiv q (F ((shearEquiv q).symm (s, h s)))).1
  have hξ₀ : ξ 0 = 0 := by simp [ξ, h0]
  have hξ' : HasDerivAt ξ 1 0 := by
    change HasDerivAt (id + q ∘ h) 1 0
    simpa only [map_zero, add_zero] using
      (hasDerivAt_id (0 : ℝ)).add (q.hasFDerivAt.comp_hasDerivAt 0 h'0)
  have hw0 : w 0 = 0 := by simp [w, hξ₀, h0]
  have hw : Tendsto w (𝓝 (0 : ℝ)) (𝓝 (0 : CenterState)) :=
    hw0 ▸ hξ'.continuousAt.tendsto.prodMk_nhds h'0.continuousAt.tendsto
  have hd : ContinuousAt (deriv h) 0 :=
    (hsmooth.derivWithin (m := 0) (by norm_num)).continuousAt
  have hK : Tendsto K (𝓝 (0 : ℝ)) (𝓝 1) := by
    have hed : deriv h 0 = 0 := h'0.deriv
    have ht := (tendsto_const_nhds (x := (1 : ℝ))
      (f := 𝓝 (0 : ℝ))).add (q.continuous.continuousAt.tendsto.comp hd.tendsto)
    simpa only [hed, map_zero, add_zero, Function.comp_def] using ht
  let ℓ : ℝ → Transverse := fun s => K s • v (ξ s) + deriv h s
  have hl : Tendsto ℓ (𝓝 (0 : ℝ)) (𝓝 (v 0)) := by
    have hxt : Tendsto ξ (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa only [hξ₀] using hξ'.continuousAt.tendsto
    have ht := (hK.smul (hv.tendsto.comp hxt)).add hd.tendsto
    simpa only [ℓ, Function.comp_def, h'0.deriv, one_smul, add_zero] using ht
  have hAinv : Tendsto (fun s => (A (w s))⁻¹) (𝓝 (0 : ℝ)) (𝓝 L⁻¹) := by
    obtain ⟨u, hu⟩ := isUnit_iff_ne_zero.mpr hdetL.ne'
    have ha : ContinuousAt Inv.inv L :=
      continuousAt_matrix_inv L (hu ▸ NormedRing.inverse_continuousAt u)
    exact ha.tendsto.comp (hL ▸ hA.tendsto.comp hw)
  let δ : ℝ → ℝ := fun s => K s - b (w s) ⬝ᵥ ((A (w s))⁻¹ *ᵥ ℓ s)
  have hδ : Tendsto δ (𝓝 (0 : ℝ)) (𝓝 (M.det / L.det)) := by
    have hmul : Continuous (fun u : Matrix (Fin 2) (Fin 2) ℝ × Transverse => u.1 *ᵥ u.2) :=
      continuous_fst.matrix_mulVec continuous_snd
    have hdot : Continuous (fun u : Transverse × Transverse => u.1 ⬝ᵥ u.2) :=
      continuous_fst.dotProduct continuous_snd
    have ht := hK.sub (hdot.continuousAt.tendsto.comp
      ((hb.tendsto.comp hw).prodMk_nhds (hmul.continuousAt.tendsto.comp
        (hAinv.prodMk_nhds hl))))
    rw [rank_one_ratio L M (v 0) (b 0) hdetL.ne' hM] at ht
    exact ht
  have hnear : ∀ᶠ s in 𝓝 (0 : ℝ), (A (w s)).det ≠ 0 := by
    have ht : Tendsto (fun s => (A (w s)).det) (𝓝 (0 : ℝ)) (𝓝 L.det) :=
      continuous_id.matrix_det.continuousAt.tendsto.comp (hL ▸ hA.tendsto.comp hw)
    exact ht.eventually_ne hdetL.ne'
  have he : ∀ᶠ s in 𝓝 (0 : ℝ), δ s * reduced s = (g ∘ ξ) s := by
    filter_upwards [hw.eventually hF, hinv, hnear] with s hs hi hne
    have hshear : (shearEquiv q).symm (s, h s) = w s := shearEquiv_symm_apply q _
    have hfirst : reduced s = (F (w s)).1 - q ((F (w s)).2) := by
      simp only [reduced, hshear, shearEquiv_apply]
    have hsecond : (F (w s)).2 = reduced s • deriv h s := by
      simpa only [hshear, shearEquiv_apply, reduced] using hi
    have hKdot : (F (w s)).1 = K s * reduced s := by
      rw [hsecond, map_smul, smul_eq_mul] at hfirst
      dsimp [K]
      nlinarith only [hfirst]
    have hl' : A (w s) *ᵥ h s = reduced s • ℓ s := by
      have hcomp := congrArg Prod.snd hs
      change (F (w s)).2 =
        A (w s) *ᵥ h s - (g (ξ s) + b (w s) ⬝ᵥ h s) • v (ξ s) at hcomp
      have hf := congrArg Prod.fst hs
      change (F (w s)).1 = g (ξ s) + b (w s) ⬝ᵥ h s at hf
      rw [← hf, hsecond, hKdot, eq_sub_iff_add_eq] at hcomp
      rw [← hcomp, show ℓ s = _ from rfl, smul_add, smul_smul, mul_comm (reduced s) (K s)]
      exact add_comm _ _
    have hsolve : h s = reduced s • ((A (w s))⁻¹ *ᵥ ℓ s) := by
      have h' := congrArg (fun u => (A (w s))⁻¹ *ᵥ u) hl'
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hne),
        Matrix.one_mulVec, Matrix.mulVec_smul] at h'
      exact h'
    have hf := congrArg Prod.fst hs
    change (F (w s)).1 = g (ξ s) + b (w s) ⬝ᵥ h s at hf
    rw [hKdot, hsolve, dotProduct_smul, smul_eq_mul] at hf
    change (K s - _) * reduced s = g (ξ s)
    nlinarith only [hf]
  have h := leading_order_of_eventual_product (leading_order_comp_tangent hg hξ₀ hξ') hδ
    (div_ne_zero hdetM.ne' hdetL.ne') he
  rwa [div_div_eq_mul_div] at h

end ZeroOneCRNT.StabilityCeilingCenterTransfer
