module

public import ZeroOneCRNT.StabilityCeilingConnectivity
public import ZeroOneCRNT.StabilityCeilingFlowIndex

set_option linter.style.header false

/-! Exceptional fibers and local exclusion by a constant shift. -/

@[expose] public section

namespace ZeroOneCRNT.StabilityCeilingExceptional

open Filter Set Metric LowMixed StabilityCeilingDynamics StabilityCeilingFlow
  StabilityCeilingFlowIndex StabilityCeilingDegree StabilityCeilingFiber
  StabilityCeilingConnectivity
open scoped Topology

/-- An attractor of a smooth field cannot be removed locally by all sufficiently
small positive shifts in a fixed direction, since its degree is minus one. -/
theorem not_attractor_of_zero_free_one_sided_shift (D : DegreeFacts) (L : LocalFlowExistence)
    {F : Vec → Vec} {U : Set Vec} {u : Vec} (hU : IsOpen U) (hF : ContDiff ℝ 1 F)
    (v : Vec) (W : Set Vec) (hW : W ∈ 𝓝 u)
    (hshift : ∀ (ε : ℝ), 0 < ε → ∀ x ∈ W, F x + ε • v ≠ 0) :
    ¬ AsymptoticallyStableIn F U u := by
  intro h
  obtain ⟨d, hd, hdeg⟩ := has_local_degree_neg_one D L hU hF h
  obtain ⟨e, he, hnz⟩ := no_small_boundary_zero_at_attractor L hU hF h
  obtain ⟨ρ, hρ, hρW⟩ := Metric.mem_nhds_iff.mp hW
  let r := min (min d e) ρ / 2
  have hmin : 0 < min (min d e) ρ := lt_min (lt_min hd he) hρ
  have hr : 0 < r := half_pos hmin
  have hlt : r < min (min d e) ρ := half_lt_self hmin
  have hrd : r < d := hlt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hre : r < e := hlt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hrρ : r < ρ := hlt.trans_le (min_le_right _ _)
  have hB : closure (ball u r) ⊆ W :=
    closure_ball_subset_closedBall.trans ((closedBall_subset_ball hrρ).trans hρW)
  have hcompact := isCompact_closure_ball (x := u) (ε := r)
  have hfront : IsCompact (frontier (ball u r)) :=
    hcompact.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hsmall : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ x ∈ frontier (ball u r), ‖ε • v‖ < ‖F x‖ := by
    apply hfront.eventually_forall_of_forall_eventually
    intro x hx
    have h0 : ‖(0 : ℝ) • v‖ < ‖F x‖ := by
      simpa only [zero_smul, norm_zero] using norm_pos_iff.mpr (hnz r ⟨hr, hre⟩ x hx)
    have ho : IsOpen {a : ℝ × Vec | ‖a.1 • v‖ < ‖F a.2‖} :=
      isOpen_lt ((continuous_fst.smul continuous_const).norm)
        ((hF.continuous.comp continuous_snd).norm)
    exact ho.mem_nhds h0
  have hp : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, hε, hεcl⟩ := (hp.and (hsmall.filter_mono nhdsWithin_le_nhds)).exists
  let G := fun x => F x + ε • v
  have hG : ContDiff ℝ 1 G := hF.add contDiff_const
  have hz (x : Vec) (hx : x ∈ closure (ball u r)) : G x ≠ 0 := hshift ε hε x (hB hx)
  have hdeq := degree_eq_of_boundary_perturbation D isOpen_ball hcompact hF.continuous
    hG.continuous (G := G) (by
      intro x hx
      simpa [G, add_sub_cancel_left] using hεcl x hx)
  have hGdeg := D.regular_sum (ball u r) G ∅ isOpen_ball hcompact hG
    (fun x hx => hz x (frontier_subset_closure hx))
    (fun x => ⟨fun hx => (Finset.notMem_empty x hx).elim,
      fun hx => (hz x (subset_closure hx.1) hx.2).elim⟩)
    (fun x hx => (Finset.notMem_empty x hx).elim)
  rw [hdeg r ⟨hr, hrd⟩] at hdeq
  simp at hGdeg
  omega

private theorem exceptional_F2 {p : Coeff21}
    (h₀ : (K0 ∘ ofCoeff21 p) = 0) (h₂ : (K2 ∘ ofCoeff21 p) = 0) (y z : ℝ) :
    F2 p y z = y * H (ofCoeff21 p z) := by
  rw [← clearedSecond_ofCoeff21, clearedSecond, quadratic,
    show K0 (ofCoeff21 p z) = 0 from congrFun h₀ z,
    show K2 (ofCoeff21 p z) = 0 from congrFun h₂ z]
  ring

private theorem H_quadratic (p : Coeff21) :
    ∃ a b c : ℝ, (fun z => H (ofCoeff21 p z)) = fun z => a * z ^ 2 + b * z + c := by
  refine ⟨row p 1 3 * row p 0 3 - row p 1 6 * row p 0 6,
    row p 1 2 * row p 0 5 + row p 1 1 * row p 0 3 + row p 1 3 * row p 0 1 -
      row p 1 4 * row p 0 6 - row p 1 6 * row p 0 4 - row p 1 5 * row p 0 2,
    H (ofCoeff21 p 0), ?_⟩
  funext z
  simp only [H, ofCoeff21]
  ring

private theorem F3_quadratic (p : Coeff21) (z : ℝ) :
    ∃ a b c : ℝ, (fun y => F3 p y z) = fun y => a * y ^ 2 + b * y + c := by
  let u := ofCoeff21 p z
  let A := row p 2 0 - row p 2 4 * z
  let B := row p 2 2 - row p 2 6 * z
  let C := row p 2 1 - row p 2 5 * z
  refine ⟨u.alpha * B + u.P * row p 2 3,
    u.D * B + u.alpha * A + u.A * row p 2 3 + u.P * C, u.D * A + u.A * C, ?_⟩
  funext y
  simp [F3, cleared, D1, N1, denominatorPoly, numeratorPoly, Bilinear.eval,
    xFree, xLinear, u, ofCoeff21, A, B, C]
  ring

private theorem quadratic_hasDerivAt (a b c z : ℝ) :
    HasDerivAt (fun t => a * t ^ 2 + b * t + c) (2 * a * z + b) z := by
  have h := (((hasDerivAt_id' z).pow 2).const_mul a).add (hasDerivAt_const_mul b)
  convert h.add_const c using 1
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
  ring

private theorem quadratic_eq_square_of_double {a b c z : ℝ}
    (hz : a * z ^ 2 + b * z + c = 0) (hd : 2 * a * z + b = 0) :
    ∀ t, a * t ^ 2 + b * t + c = a * (t - z) ^ 2 := by
  intro t
  linear_combination hz + (t - z) * hd

private theorem quadratic_isolated_of_simple {a b c z : ℝ}
    (hz : a * z ^ 2 + b * z + c = 0) (hd : 2 * a * z + b ≠ 0) :
    ∀ᶠ t in 𝓝 z, a * t ^ 2 + b * t + c = 0 → t = z := by
  have hc : ContinuousAt (fun t => a * (t + z) + b) z := by fun_prop
  have hne : a * (z + z) + b ≠ 0 := by
    convert hd using 1
    ring
  filter_upwards [hc.tendsto.eventually_ne hne] with t ht hz'
  have h : (t - z) * (a * (t + z) + b) = 0 := by
    linear_combination hz' - hz
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right ht)

private theorem clear_physical (p : Coeff21) (u : Vec) (i : Fin 2)
    (hf : physicalField p u 0 = 0) :
    cleared p (u 1) (u 2) i = D1 p (u 1) (u 2) * physicalField p u i.succ := by
  have hx := first_eq p (u 0) (u 1) (u 2)
  change physicalField p u 0 = _ at hx
  rw [hf] at hx
  exact cleared_eq p (u 0) (u 1) (u 2) (sub_eq_zero.mp hx.symm) i

private theorem no_attractor_of_cleared_sign (D : DegreeFacts) (L : LocalFlowExistence)
    (p : Coeff21) (u : Vec) (i : Fin 2) {σ : ℝ} (hσ : σ ≠ 0)
    (V : Set Vec) (hV : V ∈ 𝓝 u)
    (hD : ∀ x ∈ V, 0 < D1 p (x 1) (x 2))
    (hsign : ∀ x ∈ V, (∀ j, j ≠ i.succ → physicalField p x j = 0) →
      0 ≤ σ * cleared p (x 1) (x 2) i) :
    ¬ AsymptoticallyStableIn (physicalField p) orthant u := by
  let v : Vec := Pi.single i.succ σ
  apply not_attractor_of_zero_free_one_sided_shift D L orthant_open
    ((physicalField_smooth p).of_le le_top) v V hV
  intro ε hε x hx he
  have hother (j : Species) (hj : j ≠ i.succ) : physicalField p x j = 0 := by
    simpa only [Pi.add_apply, Pi.smul_apply, v, Pi.single_eq_of_ne hj, smul_zero, add_zero,
      Pi.zero_apply] using congrFun he j
  have hi : physicalField p x i.succ + ε * σ = 0 := by
    simpa only [Pi.add_apply, Pi.smul_apply, v, Pi.single_eq_same, smul_eq_mul, Pi.zero_apply]
      using congrFun he i.succ
  have hn : σ * physicalField p x i.succ < 0 := by
    have hmul : σ * physicalField p x i.succ = -(ε * σ ^ 2) := by linear_combination σ * hi
    rw [hmul]
    exact neg_lt_zero.mpr (mul_pos hε (sq_pos_of_ne_zero hσ))
  have hs := hsign x hx hother
  have h0 : physicalField p x 0 = 0 := hother 0 (Fin.succ_ne_zero i).symm
  rw [clear_physical p x i h0, ← mul_assoc, mul_comm σ, mul_assoc] at hs
  exact (not_lt_of_ge hs) (mul_neg_of_pos_of_neg (hD x hx) hn)

/-- Every locally asymptotically stable exceptional-fiber equilibrium is
regular. A repeated vertical or in-fiber root can be removed in a fixed
neighborhood by a one-sided constant shift of its physical row. -/
theorem exceptional_attractor_regular (D : DegreeFacts) (L : LocalFlowExistence)
    (p : Coeff21) (u : Vec)
    (h₀ : (K0 ∘ ofCoeff21 p) = 0) (h₂ : (K2 ∘ ofCoeff21 p) = 0)
    (hD : ∀ x ∈ orthant, 0 < D1 p (x 1) (x 2))
    (h : AsymptoticallyStableIn (physicalField p) orthant u) :
    detAt (physicalField p) u ≠ 0 := by
  let y := u 1
  let z := u 2
  let R := fun t => H (ofCoeff21 p t)
  have hclear (i : Fin 2) : cleared p y z i = 0 := by
    have hf : physicalField p u 0 = 0 := congrFun h.2.1 0
    rw [clear_physical p u i hf, congrFun h.2.1 i.succ]
    exact mul_zero _
  have hF2 : F2 p y z = y * R z := exceptional_F2 h₀ h₂ y z
  have hRz : R z = 0 := (mul_eq_zero.mp (hF2.symm.trans (hclear 0))).resolve_left (h.1 1).ne'
  have hF3 : F3 p y z = 0 := hclear 1
  have hNu : N1 p y z = u 0 * D1 p y z := by
    have hf := first_eq p (u 0) y z
    change physicalField p u 0 = _ at hf
    rw [congrFun h.2.1 0] at hf
    exact sub_eq_zero.mp hf.symm
  have hx : u 0 = solveX p y z := (eq_div_iff (hD u h.1).ne').mpr hNu.symm
  obtain ⟨a, b, c, hR⟩ := H_quadratic p
  obtain ⟨A, B, C, hQ⟩ := F3_quadratic p z
  change R = _ at hR
  have hdR : HasDerivAt R (2 * a * z + b) z := hR.symm ▸ quadratic_hasDerivAt a b c z
  have hdQ : HasDerivAt (fun t => F3 p t z) (2 * A * y + B) y :=
    hQ.symm ▸ quadratic_hasDerivAt A B C y
  have hdet : detAt (physicalField p) u = y * (2 * a * z + b) * (2 * A * y + B) / D1 p y z :=
    (physicalField_detAt p u).trans (exceptional_det p (u 0) y z R (hD u h.1).ne' hx
      hRz hF3 (fun s t => exceptional_F2 h₀ h₂ s t) hdR hdQ)
  have hw : orthant ∈ 𝓝 u := orthant_open.mem_nhds h.1
  have haR : a * z ^ 2 + b * z + c = 0 := congrFun hR z ▸ hRz
  by_cases hsimple : 2 * a * z + b = 0
  · exfalso
    let σ : ℝ := if 0 ≤ a then 1 else -1
    have hσ : σ ≠ 0 := by dsimp [σ]; split <;> norm_num
    have hσa : 0 ≤ σ * a := by dsimp [σ]; split <;> rename_i hs; all_goals linarith [hs]
    have hsquare t : R t = a * (t - z) ^ 2 :=
      (congrFun hR t).trans (quadratic_eq_square_of_double haR hsimple t)
    refine (no_attractor_of_cleared_sign D L p u 0 hσ orthant hw hD ?_) h
    intro x hx _
    change 0 ≤ σ * F2 p (x 1) (x 2)
    rw [exceptional_F2 h₀ h₂]
    change 0 ≤ σ * (x 1 * R (x 2))
    rw [hsquare]
    have hx1 : 0 ≤ x 1 := (hx 1).le
    nlinarith only [mul_nonneg (mul_nonneg hx1 hσa) (sq_nonneg (x 2 - z))]
  · by_cases hslope : 2 * A * y + B = 0
    · exfalso
      let σ : ℝ := if 0 ≤ A then 1 else -1
      have hσ : σ ≠ 0 := by dsimp [σ]; split <;> norm_num
      have hσA : 0 ≤ σ * A := by dsimp [σ]; split <;> rename_i hs; all_goals linarith [hs]
      have hA : A * y ^ 2 + B * y + C = 0 := congrFun hQ y ▸ hF3
      have hsquare t : F3 p t z = A * (t - y) ^ 2 :=
        (congrFun hQ t).trans (quadratic_eq_square_of_double hA hslope t)
      have hnear : ∀ᶠ t in 𝓝 z, R t = 0 → t = z := by
        rw [hR]
        exact quadratic_isolated_of_simple haR hsimple
      let V := {x : Vec | x ∈ orthant ∧ (R (x 2) = 0 → x 2 = z)}
      have hV : V ∈ 𝓝 u := (show ∀ᶠ x in 𝓝 u, x ∈ orthant from hw).and
        ((continuous_apply (2 : Species)).continuousAt.tendsto.eventually hnear)
      refine (no_attractor_of_cleared_sign D L p u 1 hσ V hV (fun _ hx => hD _ hx.1) ?_) h
      intro x hx hf
      have hzero : F2 p (x 1) (x 2) = 0 := by
        change cleared p (x 1) (x 2) 0 = 0
        rw [clear_physical p x 0 (hf 0 (by decide))]
        change D1 p (x 1) (x 2) * physicalField p x 1 = 0
        rw [hf 1 (by decide), mul_zero]
      rw [exceptional_F2 h₀ h₂] at hzero
      have hz' := hx.2 ((mul_eq_zero.mp hzero).resolve_left (hx.1 1).ne')
      change 0 ≤ σ * F3 p (x 1) (x 2)
      rw [hz', hsquare, ← mul_assoc]
      exact mul_nonneg hσA (sq_nonneg _)
    · rw [hdet]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (h.1 1).ne' hsimple) hslope) (hD u h.1).ne'

private theorem coefficients_nonneg (p : Coeff21) {z : ℝ} (hz : 0 ≤ z) :
    let k := ofCoeff21 p z
    0 ≤ k.A ∧ 0 ≤ k.P ∧ 0 ≤ k.D ∧ 0 ≤ k.alpha ∧
      0 ≤ k.C ∧ 0 ≤ k.Q ∧ 0 ≤ k.E ∧ 0 ≤ k.beta := by
  have h (i : Species) (j l : Fin 7) : 0 ≤ row p i j + row p i l * z :=
    add_nonneg (p.nonneg _ _) (mul_nonneg (p.nonneg _ _) hz)
  exact ⟨h 0 0 2, h 0 1 3, h 0 4 6, p.nonneg _ _, h 1 0 2, h 1 1 3, h 1 4 6, p.nonneg _ _⟩

private theorem coefficients_groups_pos (p : Coeff21) (h : AllRowsBothSigns p) {z : ℝ}
    (hz : 0 < z) :
    let k := ofCoeff21 p z
    0 < k.A + k.P ∧ 0 < k.D + k.alpha ∧ 0 < k.C + k.Q ∧ 0 < k.E + k.beta := by
  obtain ⟨hP₁, hD₁⟩ := signed_groups_positive p h 0 zero_lt_one hz
  obtain ⟨hP₂, hD₂⟩ := signed_groups_positive p h 1 zero_lt_one hz
  simpa [ofCoeff21, numerator, denominator, add_assoc, add_comm, add_left_comm] using
    (show _ ∧ _ ∧ _ ∧ _ from ⟨hP₁, hD₁, hP₂, hD₂⟩)

private theorem elimination_pos (p : Coeff21) (h : AllRowsBothSigns p) {y z : ℝ}
    (hy : 0 < y) (hz : 0 < z) : 0 < N1 p y z ∧ 0 < D1 p y z := by
  let k := ofCoeff21 p z
  obtain ⟨hA, hP, hD, hα, _⟩ := coefficients_nonneg p hz.le
  obtain ⟨hAP, hDα, _, _⟩ := coefficients_groups_pos p h hz
  rw [← xNumerator_ofCoeff21, ← xDenominator_ofCoeff21]
  change 0 < k.A + k.P * y ∧ 0 < k.D + k.alpha * y
  constructor
  · rcases eq_or_lt_of_le hP with hPz | hPp
    · linarith only [hAP, hPz, show k.P * y = 0 from by rw [← hPz, zero_mul]]
    · exact add_pos_of_nonneg_of_pos hA (mul_pos hPp hy)
  · rcases eq_or_lt_of_le hα with hαz | hαp
    · linarith only [hDα, hαz, show k.alpha * y = 0 from by rw [← hαz, zero_mul]]
    · exact add_pos_of_nonneg_of_pos hD (mul_pos hαp hy)

private theorem exceptional_form {p : Coeff21} (h : AllRowsBothSigns p)
    (h₀ : (K0 ∘ ofCoeff21 p) = 0) (h₂ : (K2 ∘ ofCoeff21 p) = 0)
    {z : ℝ} (hz : 0 < z) :
    let k := ofCoeff21 p z
    (0 < k.alpha → k.E = 0 ∧ k.P = 0 ∧ k.Q = 0 ∧ k.D = 0) ∧
      (k.alpha = 0 → k.A = 0 ∧ k.C = 0 ∧ k.beta = 0 ∧ 0 < k.D ∧ 0 < k.P) := by
  let k := ofCoeff21 p z
  obtain ⟨hA, hP, hD, _, hC, hQ, hE, hβ⟩ := coefficients_nonneg p hz.le
  obtain ⟨hAP, hDα, hCQ, hEβ⟩ := coefficients_groups_pos p h hz
  have hz₀ : K0 k = 0 := congrFun h₀ z
  have hz₂ : K2 k = 0 := congrFun h₂ z
  change k.C * k.D + k.Q * k.A = 0 at hz₀
  change k.alpha * k.E + k.beta * k.P = 0 at hz₂
  have hcD : k.C * k.D = 0 := by linarith only [hz₀, mul_nonneg hC hD, mul_nonneg hQ hA]
  have hqA : k.Q * k.A = 0 := by linarith only [hz₀, mul_nonneg hC hD, mul_nonneg hQ hA]
  constructor
  · intro hαp
    have hαE : k.alpha * k.E = 0 := by linarith only [hz₂, mul_nonneg hαp.le hE, mul_nonneg hβ hP]
    have he := (mul_eq_zero.mp hαE).resolve_left hαp.ne'
    have hβp : 0 < k.beta := by linarith only [he, hEβ]
    have hβP : k.beta * k.P = 0 := by linarith only [hz₂, hαE]
    have hp := (mul_eq_zero.mp hβP).resolve_left hβp.ne'
    have hAp : 0 < k.A := by linarith only [hp, hAP]
    have hq := (mul_eq_zero.mp hqA).resolve_right hAp.ne'
    have hCp : 0 < k.C := by linarith only [hq, hCQ]
    exact ⟨he, hp, hq, (mul_eq_zero.mp hcD).resolve_left hCp.ne'⟩
  · intro hα
    have hDp : 0 < k.D := by linarith only [hDα, hα]
    have hc := (mul_eq_zero.mp hcD).resolve_right hDp.ne'
    have hQp : 0 < k.Q := by linarith only [hCQ, hc]
    have ha := (mul_eq_zero.mp hqA).resolve_left hQp.ne'
    have hPp : 0 < k.P := by linarith only [hAP, ha]
    have hβP : k.beta * k.P = 0 := by rwa [hα, zero_mul, zero_add] at hz₂
    exact ⟨ha, hc, (mul_eq_zero.mp hβP).resolve_right hPp.ne', hDp, hPp⟩

private noncomputable def fiberB (p : Coeff21) (z : ℝ) : ℝ :=
  fiberLinearCoeff (row p 0 4) (row p 0 6) (row p 0 1) (row p 0 3)
    (row p 2 1) (row p 2 2) (row p 2 5) (row p 2 6) z

private def fiberC (p : Coeff21) (z : ℝ) : ℝ := row p 2 0 - row p 2 4 * z

private noncomputable def fiberA (p : Coeff21) (z : ℝ) : ℝ :=
  row p 2 3 * ((ofCoeff21 p z).P / (ofCoeff21 p z).D)

private theorem split_fiber_polynomial {p : Coeff21} {z : ℝ}
    (hα : (ofCoeff21 p z).alpha = 0) (hA : (ofCoeff21 p z).A = 0)
    (hD : 0 < (ofCoeff21 p z).D) (y : ℝ) :
    F3 p y z = (ofCoeff21 p z).D * (fiberA p z * y ^ 2 + fiberB p z * y + fiberC p z) := by
  have hn : N1 p y z = (ofCoeff21 p z).P * y := by
    rw [← xNumerator_ofCoeff21, xNumerator, hA, zero_add]
  have hd : D1 p y z = (ofCoeff21 p z).D := by
    rw [← xDenominator_ofCoeff21, xDenominator, hα, zero_mul, add_zero]
  simp only [F3, cleared, hn, hd, xFree, xLinear, Bilinear.eval, fiberA, fiberB, fiberC]
  simp only [fiberLinearCoeff, ofCoeff21] at *
  simp
  field_simp [hD.ne']
  ring

private theorem exceptional_state_data {p : Coeff21} (h : AllRowsBothSigns p)
    (h₀ : (K0 ∘ ofCoeff21 p) = 0) (h₂ : (K2 ∘ ofCoeff21 p) = 0)
    {x y z : ℝ} (hs : IsNondegeneratePosSS21 p (x, y, z)) :
    x = solveX p y z ∧ H (ofCoeff21 p z) = 0 ∧ F3 p y z = 0 ∧
      deriv (H ∘ ofCoeff21 p) z ≠ 0 ∧ deriv (fun t => F3 p t z) y ≠ 0 ∧
      detJ21 p (x, y, z) =
        y * deriv (H ∘ ofCoeff21 p) z * deriv (fun t => F3 p t z) y / D1 p y z := by
  obtain ⟨hN, hD⟩ := elimination_pos p h hs.1.1.2.1 hs.1.1.2.2
  obtain ⟨hx, hF₂, hF₃⟩ := (x_elimination_iff p hs.1.1.2.1 hs.1.1.2.2 hN hD).mp hs.1
  rw [exceptional_F2 h₀ h₂] at hF₂
  have hHz := (mul_eq_zero.mp hF₂).resolve_left hs.1.1.2.1.ne'
  have hHd : DifferentiableAt ℝ (H ∘ ofCoeff21 p) z := by
    obtain ⟨a, b, c, he⟩ := H_quadratic p
    change (H ∘ ofCoeff21 p) = _ at he
    rw [he]
    exact (quadratic_hasDerivAt a b c z).differentiableAt
  have hFd : DifferentiableAt ℝ (fun t => F3 p t z) y := by
    obtain ⟨a, b, c, he⟩ := F3_quadratic p z
    rw [he]
    exact (quadratic_hasDerivAt a b c y).differentiableAt
  have he := exceptional_det p x y z (H ∘ ofCoeff21 p) hD.ne' hx hHz hF₃
    (fun s t => exceptional_F2 h₀ h₂ s t) hHd.hasDerivAt hFd.hasDerivAt
  refine ⟨hx, hHz, hF₃, ?_, ?_, he⟩
  · intro hd
    apply hs.2
    rw [he, hd, mul_zero, zero_mul, zero_div]
  · intro hd
    apply hs.2
    rw [he, hd, mul_zero, zero_div]

private theorem exceptional_H_slopes_opposite {p : Coeff21} {z₁ z₂ : ℝ}
    (hz : z₁ < z₂) (h₁ : H (ofCoeff21 p z₁) = 0) (h₂ : H (ofCoeff21 p z₂) = 0)
    (hs₁ : deriv (H ∘ ofCoeff21 p) z₁ ≠ 0) :
    deriv (H ∘ ofCoeff21 p) z₁ * deriv (H ∘ ofCoeff21 p) z₂ < 0 := by
  obtain ⟨a, b, c, he⟩ := H_quadratic p
  change (H ∘ ofCoeff21 p) = _ at he
  change (H ∘ ofCoeff21 p) z₁ = 0 at h₁
  change (H ∘ ofCoeff21 p) z₂ = 0 at h₂
  rw [he] at h₁ h₂ hs₁ ⊢
  simp only [(quadratic_hasDerivAt a b c _).deriv] at hs₁ ⊢
  exact quadratic_root_slopes_mul_neg hz h₁ h₂ hs₁

private theorem exceptional_H_deriv_const_if_alpha_pos {p : Coeff21}
    (h : AllRowsBothSigns p) (h₀ : (K0 ∘ ofCoeff21 p) = 0)
    (h₂ : (K2 ∘ ofCoeff21 p) = 0) (hα : 0 < row p 0 5) {z : ℝ} (hz : 0 < z) :
    deriv (H ∘ ofCoeff21 p) z = row p 1 2 * row p 0 5 - row p 1 5 * row p 0 2 := by
  let f := fun t : ℝ => (row p 1 0 + row p 1 2 * t) * row p 0 5 -
    row p 1 5 * (row p 0 0 + row p 0 2 * t)
  have he : (H ∘ ofCoeff21 p) =ᶠ[𝓝 z] f := by
    filter_upwards [Ioi_mem_nhds hz] with t ht
    obtain ⟨hE, hP, hQ, hD⟩ := (exceptional_form h h₀ h₂ ht).1 hα
    simp only [Function.comp_apply, H, hE, hP, hQ, hD, zero_mul, add_zero, sub_zero]
    rfl
  rw [he.deriv_eq]
  have h1 := ((hasDerivAt_const_mul (x := z) (row p 1 2)).const_add
    (row p 1 0)).mul_const (row p 0 5)
  have h2 := ((hasDerivAt_const_mul (x := z) (row p 0 2)).const_add
    (row p 0 0)).const_mul (row p 1 5)
  simpa only [f, Pi.sub_def] using (h1.sub h2).deriv

private theorem split_poly_slope {p : Coeff21} {z y : ℝ}
    (hα : (ofCoeff21 p z).alpha = 0) (hA : (ofCoeff21 p z).A = 0)
    (hD : 0 < (ofCoeff21 p z).D) :
    deriv (fun t => F3 p t z) y = (ofCoeff21 p z).D * (2 * fiberA p z * y + fiberB p z) := by
  have he : (fun t => F3 p t z) = fun t =>
      (ofCoeff21 p z).D * (fiberA p z * t ^ 2 + fiberB p z * t + fiberC p z) :=
    funext (split_fiber_polynomial hα hA hD)
  rw [he]
  exact ((quadratic_hasDerivAt _ _ _ _).const_mul _).deriv

private theorem exceptional_regular_from_roots {p : Coeff21} (h : AllRowsBothSigns p)
    (h₀ : (K0 ∘ ofCoeff21 p) = 0) (h₂ : (K2 ∘ ofCoeff21 p) = 0)
    {y z : ℝ} (hy : 0 < y) (hz : 0 < z) (hH : H (ofCoeff21 p z) = 0)
    (hF₃ : F3 p y z = 0) (hdH : deriv (H ∘ ofCoeff21 p) z ≠ 0)
    (hdF₃ : deriv (fun t => F3 p t z) y ≠ 0) :
    IsNondegeneratePosSS21 p (solveX p y z, y, z) := by
  obtain ⟨hN, hD⟩ := elimination_pos p h hy hz
  have hF₂ : F2 p y z = 0 := by rw [exceptional_F2 h₀ h₂, hH, mul_zero]
  refine ⟨(x_elimination_iff p hy hz hN hD).mpr ⟨rfl, hF₂, hF₃⟩, ?_⟩
  have hR : HasDerivAt (H ∘ ofCoeff21 p) (deriv (H ∘ ofCoeff21 p) z) z := by
    obtain ⟨a, b, c, he⟩ := H_quadratic p
    change (H ∘ ofCoeff21 p) = _ at he
    rw [he]
    exact (quadratic_hasDerivAt a b c z).differentiableAt.hasDerivAt
  have hQ : HasDerivAt (fun t => F3 p t z) (deriv (fun t => F3 p t z) y) y := by
    obtain ⟨a, b, c, he⟩ := F3_quadratic p z
    rw [he]
    exact (quadratic_hasDerivAt a b c y).differentiableAt.hasDerivAt
  rw [exceptional_det p (solveX p y z) y z (H ∘ ofCoeff21 p) hD.ne' rfl
    hH hF₃ (fun s t => exceptional_F2 h₀ h₂ s t) hR hQ]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero hy.ne' hdH) hdF₃) hD.ne'

/-- If two distinct exceptional fibers each have one regular positive
equilibrium, their physical determinants have opposite signs. -/
theorem split_regular_fiber_determinants_opposite {p : Coeff21} (h : AllRowsBothSigns p)
    (h₀ : (K0 ∘ ofCoeff21 p) = 0) (h₂ : (K2 ∘ ofCoeff21 p) = 0)
    {x₁ x₂ y₁ y₂ z₁ z₂ : ℝ} (hz : z₁ < z₂)
    (h₁ : IsNondegeneratePosSS21 p (x₁, y₁, z₁))
    (h₂' : IsNondegeneratePosSS21 p (x₂, y₂, z₂))
    (huniq₁ : ∀ v, 0 < v → IsNondegeneratePosSS21 p (solveX p v z₁, v, z₁) → v = y₁)
    (huniq₂ : ∀ v, 0 < v → IsNondegeneratePosSS21 p (solveX p v z₂, v, z₂) → v = y₂) :
    detJ21 p (x₁, y₁, z₁) * detJ21 p (x₂, y₂, z₂) < 0 := by
  obtain ⟨_, hH₁, hF₁, hd₁, hs₁, hdJ₁⟩ := exceptional_state_data h h₀ h₂ h₁
  obtain ⟨_, hH₂, hF₂, hd₂, hs₂, hdJ₂⟩ := exceptional_state_data h h₀ h₂ h₂'
  have hz₁ : 0 < z₁ := h₁.1.1.2.2
  have hz₂ : 0 < z₂ := hz₁.trans hz
  have hy₁ : 0 < y₁ := h₁.1.1.2.1
  have hy₂ : 0 < y₂ := h₂'.1.1.2.1
  have hR := exceptional_H_slopes_opposite hz hH₁ hH₂ hd₁
  have hα : row p 0 5 = 0 := by
    by_contra hn
    have hp : 0 < row p 0 5 := lt_of_le_of_ne (p.nonneg _ _) (fun he => hn he.symm)
    rw [exceptional_H_deriv_const_if_alpha_pos h h₀ h₂ hp hz₁,
      exceptional_H_deriv_const_if_alpha_pos h h₀ h₂ hp hz₂, ← pow_two] at hR
    exact (not_lt_of_ge (sq_nonneg _)) hR
  obtain ⟨hA₁, _, _, hD₁, hP₁⟩ := (exceptional_form h h₀ h₂ hz₁).2 hα
  obtain ⟨hA₂, _, _, hD₂, hP₂⟩ := (exceptional_form h h₀ h₂ hz₂).2 hα
  have hpoly₁ := split_fiber_polynomial (p := p) (z := z₁) hα hA₁ hD₁
  have hpoly₂ := split_fiber_polynomial (p := p) (z := z₂) hα hA₂ hD₂
  rw [hpoly₁] at hF₁
  rw [hpoly₂] at hF₂
  have hr₁ := (mul_eq_zero.mp hF₁).resolve_left hD₁.ne'
  have hr₂ := (mul_eq_zero.mp hF₂).resolve_left hD₂.ne'
  have hslope₁ (y : ℝ) := split_poly_slope (p := p) (z := z₁) (y := y) hα hA₁ hD₁
  have hslope₂ (y : ℝ) := split_poly_slope (p := p) (z := z₂) (y := y) hα hA₂ hD₂
  have huniq₁' (v : ℝ) (hv : 0 < v) (he : fiberA p z₁ * v ^ 2 + fiberB p z₁ * v + fiberC p z₁ = 0)
      (hn : 2 * fiberA p z₁ * v + fiberB p z₁ ≠ 0) : v = y₁ := by
    apply huniq₁ v hv
    refine exceptional_regular_from_roots h h₀ h₂ hv hz₁ hH₁ ?_ hd₁ ?_
    · rw [hpoly₁, he, mul_zero]
    · rw [hslope₁]
      exact mul_ne_zero hD₁.ne' hn
  have huniq₂' (v : ℝ) (hv : 0 < v) (he : fiberA p z₂ * v ^ 2 + fiberB p z₂ * v + fiberC p z₂ = 0)
      (hn : 2 * fiberA p z₂ * v + fiberB p z₂ ≠ 0) : v = y₂ := by
    apply huniq₂ v hv
    refine exceptional_regular_from_roots h h₀ h₂ hv hz₂ hH₂ ?_ hd₂ ?_
    · rw [hpoly₂, he, mul_zero]
    · rw [hslope₂]
      exact mul_ne_zero hD₂.ne' hn
  rw [hslope₁] at hs₁ hdJ₁
  rw [hslope₂] at hs₂ hdJ₂
  have hD_eq (y z : ℝ) : D1 p y z = (ofCoeff21 p z).D := by
    rw [← xDenominator_ofCoeff21, xDenominator, show (ofCoeff21 p z).alpha = 0 from hα, zero_mul,
      add_zero]
  rw [hD_eq] at hdJ₁ hdJ₂
  have hd (z y d b : ℝ) (hp : 0 < (ofCoeff21 p z).D) :
      y * d * ((ofCoeff21 p z).D * b) / (ofCoeff21 p z).D = (y * d) * b := by
    field_simp [hp.ne']
  rw [hd _ _ _ _ hD₁] at hdJ₁
  rw [hd _ _ _ _ hD₂] at hdJ₂
  have hc : fiberC p z₂ ≤ fiberC p z₁ := by
    unfold fiberC
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left hz.le
      (show 0 ≤ row p 2 4 from p.nonneg _ _)) _
  have hW := weighted_fiber_linearCoeff_antitone hz₁ hz.le hD₁ hD₂
    (add_nonneg (mul_nonneg (p.nonneg 2 (rowReactant 2 2)) (p.nonneg 0 (rowReactant 0 4)))
      (mul_nonneg (p.nonneg 2 (rowReactant 2 1)) (p.nonneg 0 (rowReactant 0 1))))
    (add_nonneg (mul_nonneg (p.nonneg 2 (rowReactant 2 6)) (p.nonneg 0 (rowReactant 0 6)))
      (mul_nonneg (p.nonneg 2 (rowReactant 2 5)) (p.nonneg 0 (rowReactant 0 3))))
  have hdR : (y₁ * deriv (H ∘ ofCoeff21 p) z₁) * (y₂ * deriv (H ∘ ofCoeff21 p) z₂) < 0 := by
    calc
      _ = (y₁ * y₂) * (deriv (H ∘ ofCoeff21 p) z₁ * deriv (H ∘ ofCoeff21 p) z₂) := by ring
      _ < 0 := mul_neg_of_pos_of_neg (mul_pos hy₁ hy₂) hR
  rw [hdJ₁, hdJ₂]
  exact split_fiber_det_mul_neg hy₁ hy₂ (div_pos hP₁ hD₁) (div_pos hP₂ hD₂)
    (p.nonneg 2 (rowReactant 2 3)) (div_pos hD₁ hz₁) (div_pos hD₂ hz₂) hr₁ hr₂ huniq₁' huniq₂'
    (fun e => hs₁ (by rw [show 2 * fiberA p z₁ * y₁ + fiberB p z₁ = 0 from e, mul_zero]))
    (fun e => hs₂ (by rw [show 2 * fiberA p z₂ * y₂ + fiberB p z₂ = 0 from e, mul_zero]))
    hc hW hdR

/-- A regular positive equilibrium on an exceptional fiber gives a simple
vertical root of the scalar polynomial defining the fibers. -/
theorem exceptional_regular_vertical_root {p : Coeff21} (h : AllRowsBothSigns p)
    (h₀ : (K0 ∘ ofCoeff21 p) = 0) (h₂ : (K2 ∘ ofCoeff21 p) = 0)
    {x y z : ℝ} (hs : IsNondegeneratePosSS21 p (x, y, z)) :
    H (ofCoeff21 p z) = 0 ∧ deriv (H ∘ ofCoeff21 p) z ≠ 0 ∧ x = solveX p y z := by
  obtain ⟨hx, hH, _, hdH, _, _⟩ := exceptional_state_data h h₀ h₂ hs
  exact ⟨hH, hdH, hx⟩

/-- Distinct simple roots of the exceptional vertical polynomial have
opposite slopes irrespective of their order. -/
theorem exceptional_simple_vertical_slopes_opposite {p : Coeff21} {z₁ z₂ : ℝ}
    (hz : z₁ ≠ z₂) (h₁ : H (ofCoeff21 p z₁) = 0) (h₂ : H (ofCoeff21 p z₂) = 0)
    (hs₁ : deriv (H ∘ ofCoeff21 p) z₁ ≠ 0) (hs₂ : deriv (H ∘ ofCoeff21 p) z₂ ≠ 0) :
    deriv (H ∘ ofCoeff21 p) z₁ * deriv (H ∘ ofCoeff21 p) z₂ < 0 := by
  rcases lt_or_gt_of_ne hz with hz' | hz'
  · exact exceptional_H_slopes_opposite hz' h₁ h₂ hs₁
  · rw [mul_comm]
    exact exceptional_H_slopes_opposite hz' h₂ h₁ hs₂

/-- Two distinct regular equilibria on a single exceptional fiber have
opposite signs of the physical determinant. -/
theorem same_regular_fiber_determinants_opposite {p : Coeff21} (h : AllRowsBothSigns p)
    (h₀ : (K0 ∘ ofCoeff21 p) = 0) (h₂ : (K2 ∘ ofCoeff21 p) = 0)
    {x₁ x₂ y₁ y₂ z : ℝ} (hy : y₁ ≠ y₂)
    (h₁ : IsNondegeneratePosSS21 p (x₁, y₁, z))
    (h₂' : IsNondegeneratePosSS21 p (x₂, y₂, z)) :
    detJ21 p (x₁, y₁, z) * detJ21 p (x₂, y₂, z) < 0 := by
  obtain ⟨_, _, hF₁, hd, hs₁, hdJ₁⟩ := exceptional_state_data h h₀ h₂ h₁
  obtain ⟨_, _, hF₂, _, hs₂, hdJ₂⟩ := exceptional_state_data h h₀ h₂ h₂'
  have hF : deriv (fun t => F3 p t z) y₁ * deriv (fun t => F3 p t z) y₂ < 0 := by
    obtain ⟨a, b, c, hq⟩ := F3_quadratic p z
    have hz₁ : a * y₁ ^ 2 + b * y₁ + c = 0 := congrFun hq y₁ ▸ hF₁
    have hz₂ : a * y₂ ^ 2 + b * y₂ + c = 0 := congrFun hq y₂ ▸ hF₂
    rw [hq] at hs₁ hs₂ ⊢
    simp only [(quadratic_hasDerivAt _ _ _ _).deriv] at hs₁ hs₂ ⊢
    rcases lt_or_gt_of_ne hy with hl | hl
    · exact quadratic_root_slopes_mul_neg hl hz₁ hz₂ hs₁
    · rw [mul_comm]
      exact quadratic_root_slopes_mul_neg hl hz₂ hz₁ hs₂
  have hy₁ : 0 < y₁ := h₁.1.1.2.1
  have hy₂ : 0 < y₂ := h₂'.1.1.2.1
  obtain ⟨_, hD₁⟩ := elimination_pos p h hy₁ h₁.1.1.2.2
  obtain ⟨_, hD₂⟩ := elimination_pos p h hy₂ h₂'.1.1.2.2
  rw [hdJ₁, hdJ₂, ← mul_div_mul_comm]
  apply div_neg_of_neg_of_pos _ (mul_pos hD₁ hD₂)
  calc
    _ = (y₁ * y₂ * (deriv (H ∘ ofCoeff21 p) z) ^ 2) *
      (deriv (fun t => F3 p t z) y₁ * deriv (fun t => F3 p t z) y₂) := by ring
    _ < 0 := mul_neg_of_pos_of_neg (mul_pos (mul_pos hy₁ hy₂) (sq_pos_of_ne_zero hd)) hF

/-- With both row sign groups present, an exceptional-fiber attractor is
regular. This supplies the D₁ positivity in `exceptional_attractor_regular`. -/
theorem exceptional_attractor_regular_of_rows (D : DegreeFacts) (L : LocalFlowExistence)
    (p : Coeff21) (u : Vec) (hrows : AllRowsBothSigns p)
    (h₀ : (K0 ∘ ofCoeff21 p) = 0) (h₂ : (K2 ∘ ofCoeff21 p) = 0)
    (h : AsymptoticallyStableIn (physicalField p) orthant u) :
    detAt (physicalField p) u ≠ 0 :=
  exceptional_attractor_regular D L p u h₀ h₂
    (fun _ hx => (elimination_pos p hrows (hx 1) (hx 2)).2) h

end ZeroOneCRNT.StabilityCeilingExceptional
