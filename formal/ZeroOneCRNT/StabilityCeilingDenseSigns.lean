module

public import ZeroOneCRNT.StabilityCeilingCone
public import ZeroOneCRNT.StabilityCeilingResidual

set_option linter.style.header false

/-! Endpoint signs of the physical scalar residual for dense coefficients. -/

@[expose] public section

namespace ZeroOneCRNT.StabilityCeilingDenseSigns

open Filter Set StabilityCeilingFiber StabilityCeilingGraph StabilityCeilingResidual
  StabilityCeilingCone
open scoped Topology

private noncomputable def positiveRoot (k₀ h k₂ : ℝ) : ℝ :=
  (h + Real.sqrt (h ^ 2 + 4 * k₀ * k₂)) / (2 * k₂)

private theorem positiveRoot_continuousAt {k₀ h k₂ : ℝ → ℝ} {t : ℝ}
    (h₀ : ContinuousAt k₀ t) (hh : ContinuousAt h t) (h₂ : ContinuousAt k₂ t)
    (hne : k₂ t ≠ 0) : ContinuousAt (fun z => positiveRoot (k₀ z) (h z) (k₂ z)) t := by
  have hnum : ContinuousAt (fun z => h z + Real.sqrt (h z ^ 2 + 4 * k₀ z * k₂ z)) t := by
    fun_prop
  have hden : ContinuousAt (fun z => 2 * k₂ z) t := by fun_prop
  exact hnum.div hden (mul_ne_zero (by norm_num) hne)

private theorem graph_first_two {p : Coeff21} (g : PositiveGraph p) {z : ℝ} (hz : z ∈ g.domain)
    (hN : 0 < N1 p (g.y z) z) (hD : 0 < D1 p (g.y z) z) :
    g.x z = solveX p (g.y z) z ∧ clearedSecond (ofCoeff21 p z) (g.y z) = 0 := by
  obtain ⟨_, hx, hy, hf₁, hf₂⟩ := (g.positive_pair_iff z (g.x z) (g.y z)).mpr ⟨hz, rfl, rfl⟩
  have h := (positive_zeros_iff (ofCoeff21 p z) hy
    ((xNumerator_ofCoeff21 p (g.y z) z).symm ▸ hN)
    ((xDenominator_ofCoeff21 p (g.y z) z).symm ▸ hD)).mp
    ⟨hx, hy, (first_ofCoeff21 _ _ _ _).trans hf₁, (second_ofCoeff21 _ _ _ _).trans hf₂⟩
  simpa only [xNumerator_ofCoeff21, xDenominator_ofCoeff21, solveX] using h

private theorem dense_N1_D1 (p : Coeff21) (hp : ∀ i r, 0 < p.coeff i r) {y z : ℝ}
    (hy : 0 < y) (hz : 0 ≤ z) : 0 < N1 p y z ∧ 0 < D1 p y z := by
  have hr (i : Species) (j : Fin 7) : 0 < row p i j := hp _ _
  simp only [N1, D1, numeratorPoly, denominatorPoly, Bilinear.eval, zero_mul, add_zero]
  exact ⟨add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg (add_pos (hr 0 0) (mul_pos (hr 0 1) hy))
      (mul_nonneg (hr 0 2).le hz)) (mul_nonneg (mul_pos (hr 0 3) hy).le hz),
    add_pos_of_pos_of_nonneg (add_pos (hr 0 4) (mul_pos (hr 0 5) hy))
      (mul_nonneg (hr 0 6).le hz)⟩

private theorem dense_K0_K2 (p : Coeff21) (hp : ∀ i r, 0 < p.coeff i r) {z : ℝ}
    (hz : 0 ≤ z) : 0 < K0 (ofCoeff21 p z) ∧ 0 < K2 (ofCoeff21 p z) := by
  have h (i : Species) (j k : Fin 7) : 0 < row p i j + row p i k * z :=
    add_pos_of_pos_of_nonneg (hp _ _) (mul_nonneg (hp _ _).le hz)
  exact ⟨add_pos (mul_pos (h 1 0 2) (h 0 4 6)) (mul_pos (h 1 1 3) (h 0 0 2)),
    add_pos (mul_pos (hp 0 _) (h 1 4 6)) (mul_pos (hp 1 _) (h 0 1 3))⟩

/-- The dense residual is strictly positive immediately to the right of zero. -/
theorem dense_residual_pos_near_zero (p : Coeff21) (hp : ∀ i r, 0 < p.coeff i r)
    (g : PositiveGraph p) (haxis : g.domain = Ioi 0) :
    ∀ᶠ z in 𝓝[>] (0 : ℝ), 0 < residual g z := by
  let Y := fun z => positiveRoot (K0 (ofCoeff21 p z)) (H (ofCoeff21 p z)) (K2 (ofCoeff21 p z))
  let X := fun z => solveX p (Y z) z
  let G := fun z => coord (f21 p (X z, Y z, z)) 2
  have hK := dense_K0_K2 p hp (z := 0) le_rfl
  have hY : ContinuousAt Y 0 := by
    apply positiveRoot_continuousAt (t := 0) (k₂ := fun z => K2 (ofCoeff21 p z)) ?_ ?_ ?_ hK.2.ne'
    all_goals simp only [K0, H, K2, ofCoeff21]; fun_prop
  have hYpos : 0 < Y 0 := ((positive_root_iff_of_pos hK.1 hK.2).mpr rfl).1
  have hXD := dense_N1_D1 p hp hYpos (le_refl 0)
  have hX : ContinuousAt X 0 := by
    have hnum : ContinuousAt (fun z => N1 p (Y z) z) 0 := by
      unfold N1 numeratorPoly Bilinear.eval
      fun_prop
    have hden : ContinuousAt (fun z => D1 p (Y z) z) 0 := by
      unfold D1 denominatorPoly Bilinear.eval
      fun_prop
    exact hnum.div hden hXD.2.ne'
  have hXpos : 0 < X 0 := div_pos hXD.1 hXD.2
  have he (z : ℝ) : G z = rowEval (row p 2) z (X z) (Y z) := by
    unfold G
    rw [f21_eq_rows]
    rfl
  have hG : ContinuousAt G 0 := by
    rw [funext he]
    unfold rowEval numerator denominator
    fun_prop
  have hGpos : 0 < G 0 := by
    rw [he]
    simp only [rowEval, numerator, zero_mul, sub_zero]
    exact add_pos (add_pos (add_pos (hp 2 _) (mul_pos (hp 2 _) hXpos)) (mul_pos (hp 2 _) hYpos))
      (mul_pos (mul_pos (hp 2 _) hXpos) hYpos)
  have hpNear : ∀ᶠ z in 𝓝 (0 : ℝ), 0 < G z := hG.eventually (Ioi_mem_nhds hGpos)
  filter_upwards [hpNear.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hpz hz
  have hzg : z ∈ g.domain := haxis ▸ hz
  have hYz := (g.positive_of_mem z hzg).2.2
  obtain ⟨hN, hD⟩ := dense_N1_D1 p hp hYz hz.le
  obtain ⟨hx, hz₀⟩ := graph_first_two g hzg hN hD
  have hKz := dense_K0_K2 p hp hz.le
  have hy : g.y z = Y z := (positive_root_iff_of_pos hKz.1 hKz.2).mp ⟨hYz, hz₀⟩
  have hxe : g.x z = X z := by simpa only [hy, X] using hx
  simpa only [StabilityCeilingResidual.residual, hy, hxe, G] using hpz

/-- The quadratic coefficient determinant forces the leading implicit block
minor to be positive. -/
theorem leading_minor_pos_of_det_pos (p : Coeff21) (hd : 0 < (quadraticMatrix p).det) :
    0 < row p 0 3 * row p 1 3 - row p 0 6 * row p 1 6 := by
  have h (i : Species) (j : Fin 7) : 0 ≤ row p i j := p.nonneg _ _
  simp [quadraticMatrix, Matrix.det_fin_three] at hd
  by_contra! hle
  nlinarith only [hd, mul_nonpos_of_nonneg_of_nonpos (h 2 3) hle,
    mul_nonneg (mul_nonneg (h 0 3) (h 1 5)) (h 2 5),
    mul_nonneg (mul_nonneg (h 0 5) (h 1 3)) (h 2 6),
    mul_nonneg (mul_nonneg (h 0 5) (h 1 6)) (h 2 5),
    mul_nonneg (mul_nonneg (h 0 6) (h 1 5)) (h 2 6)]

private def leadingMinor (p : Coeff21) : ℝ :=
  row p 0 3 * row p 1 3 - row p 0 6 * row p 1 6

/-- The affine coefficient functions after division by z and substitution t=1/z. -/
private def inverseData (p : Coeff21) (t : ℝ) : Coefficients where
  A := row p 0 0 * t + row p 0 2
  P := row p 0 1 * t + row p 0 3
  D := row p 0 4 * t + row p 0 6
  alpha := row p 0 5
  C := row p 1 0 * t + row p 1 2
  Q := row p 1 1 * t + row p 1 3
  E := row p 1 4 * t + row p 1 6
  beta := row p 1 5

private def inverseConstant (p : Coeff21) (t : ℝ) : ℝ := t * K0 (inverseData p t)

private def inverseLinear (p : Coeff21) (t : ℝ) : ℝ :=
  let c := inverseData p t
  t * (c.C * c.alpha - c.beta * c.A) + c.Q * c.P - c.E * c.D

private noncomputable def inverseY (p : Coeff21) (t : ℝ) : ℝ :=
  positiveRoot (inverseConstant p t) (inverseLinear p t) (K2 (inverseData p t))

private noncomputable def inverseX (p : Coeff21) (t : ℝ) : ℝ :=
  let c := inverseData p t
  (c.A * t + c.P * inverseY p t) / (c.D + c.alpha * inverseY p t)

private noncomputable def inverseResidual (p : Coeff21) (t : ℝ) : ℝ :=
  let X := inverseX p t
  let Y := inverseY p t
  row p 2 0 * t ^ 2 + (row p 2 1 * t - row p 2 5) * X + (row p 2 2 * t - row p 2 6) * Y +
    row p 2 3 * X * Y - row p 2 4 * t

private theorem inverseData_eq (p : Coeff21) {z : ℝ} (hz : z ≠ 0) :
    inverseData p z⁻¹ =
      let c := ofCoeff21 p z
      ⟨c.A / z, c.P / z, c.D / z, c.alpha, c.C / z, c.Q / z, c.E / z, c.beta⟩ := by
  unfold inverseData ofCoeff21
  congr 1 <;> field_simp [hz]

private theorem inverse_scalars (p : Coeff21) {z : ℝ} (hz : z ≠ 0) :
    inverseConstant p z⁻¹ = K0 (ofCoeff21 p z) / z ^ 3 ∧
      inverseLinear p z⁻¹ = H (ofCoeff21 p z) / z ^ 2 ∧
      K2 (inverseData p z⁻¹) = K2 (ofCoeff21 p z) / z := by
  constructor
  · rw [inverseConstant, inverseData_eq p hz]
    unfold K0
    dsimp only
    field_simp [hz]
  · constructor
    · rw [inverseLinear, inverseData_eq p hz]
      unfold H
      dsimp only
      field_simp [hz]
      ring
    · rw [inverseData_eq p hz]
      unfold K2
      dsimp only
      field_simp [hz]

private theorem inverseResidual_eq (p : Coeff21) (hp : ∀ i r, 0 < p.coeff i r)
    (g : PositiveGraph p) {z : ℝ} (hz : z ∈ g.domain) :
    inverseResidual p z⁻¹ = residual g z / z ^ 2 := by
  obtain ⟨hzp, _, hyp⟩ := g.positive_of_mem z hz
  obtain ⟨hN, hD⟩ := dense_N1_D1 p hp hyp hzp.le
  obtain ⟨hx, hzero⟩ := graph_first_two g hz hN hD
  obtain ⟨hK₀, hK₂⟩ := dense_K0_K2 p hp hzp.le
  obtain ⟨hs₀, hsH, hs₂⟩ := inverse_scalars p hzp.ne'
  have heY : g.y z / z = inverseY p z⁻¹ := by
    apply (positive_root_iff_of_pos (k0 := inverseConstant p z⁻¹) (h := inverseLinear p z⁻¹)
      (k2 := K2 (inverseData p z⁻¹)) ?_ ?_).mp
    · refine ⟨div_pos hyp hzp, ?_⟩
      simp only [quadratic, hs₀, hsH, hs₂]
      have he : K0 (ofCoeff21 p z) + H (ofCoeff21 p z) * g.y z -
          K2 (ofCoeff21 p z) * (g.y z) ^ 2 = 0 := hzero
      field_simp [hzp.ne']
      nlinarith only [he]
    · rw [hs₀]; positivity
    · rw [hs₂]; positivity
  have heX : inverseX p z⁻¹ = g.x z / z := by
    let c := ofCoeff21 p z
    let y := g.y z
    have hnum : c.A / z * z⁻¹ + c.P / z * (y / z) = (c.A + c.P * y) / z ^ 2 := by
      field_simp [hzp.ne']
    have hden : c.D / z + c.alpha * (y / z) = (c.D + c.alpha * y) / z := by
      field_simp [hzp.ne']
    have hden₀ : c.D + c.alpha * y ≠ 0 :=
      ((xDenominator_ofCoeff21 p y z).symm ▸ hD).ne'
    have hx' : g.x z = (c.A + c.P * y) / (c.D + c.alpha * y) := by
      rw [hx, solveX, ← xNumerator_ofCoeff21 p y z, ← xDenominator_ofCoeff21 p y z]
      rfl
    rw [inverseX, inverseData_eq p hzp.ne', ← heY]
    change (c.A / z * z⁻¹ + c.P / z * (y / z)) / (c.D / z + c.alpha * (y / z)) = _
    rw [hnum, hden, hx']
    field_simp [hzp.ne', hden₀]
  rw [inverseResidual, heX, ← heY, StabilityCeilingResidual.residual, f21_eq_rows]
  change _ = rowEval (row p 2) z (g.x z) (g.y z) / z ^ 2
  unfold rowEval numerator denominator
  field_simp [hzp.ne']
  ring

private theorem leading_residual_pos (p : Coeff21) (hp : 0 < (quadraticMatrix p).det)
    {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y)
    (hx : row p 0 3 * Y - row p 0 6 * X = row p 0 5 * X * Y)
    (hy : row p 1 3 * X - row p 1 6 * Y = row p 1 5 * X * Y) :
    0 < row p 2 3 * X * Y - row p 2 5 * X - row p 2 6 * Y := by
  have hminor : 0 < leadingMinor p := leading_minor_pos_of_det_pos p hp
  have hx' : leadingMinor p * X = (row p 1 6 * row p 0 5 + row p 0 3 * row p 1 5) * X * Y := by
    unfold leadingMinor
    linear_combination row p 1 6 * hx + row p 0 3 * hy
  have hy' : leadingMinor p * Y = (row p 1 3 * row p 0 5 + row p 0 6 * row p 1 5) * X * Y := by
    unfold leadingMinor
    linear_combination row p 1 3 * hx + row p 0 6 * hy
  have hSchur :
      leadingMinor p * (row p 2 3 * X * Y - row p 2 5 * X - row p 2 6 * Y) =
        (quadraticMatrix p).det * X * Y := by
    unfold leadingMinor at hx' hy'
    simp [quadraticMatrix, Matrix.det_fin_three, leadingMinor]
    linear_combination -row p 2 5 * hx' - row p 2 6 * hy'
  have hpos := mul_pos (mul_pos hp hX) hY
  rw [← hSchur] at hpos
  by_contra! hn
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hminor.le hn)) hpos

/-- With a positive quadratic coefficient determinant, the dense scalar
residual is positive for all sufficiently large third coordinates. -/
theorem dense_residual_eventually_pos_of_det_pos (p : Coeff21)
    (hp : ∀ i r, 0 < p.coeff i r) (hd : 0 < (quadraticMatrix p).det)
    (g : PositiveGraph p) (haxis : g.domain = Ioi 0) :
    ∀ᶠ z in atTop, 0 < residual g z := by
  let k := K2 (inverseData p 0)
  let Y := inverseY p 0
  let X := inverseX p 0
  let d := row p 0 6 + row p 0 5 * Y
  have hr (i : Species) (j : Fin 7) : 0 < row p i j := hp _ _
  have hm : 0 < leadingMinor p := leading_minor_pos_of_det_pos p hd
  have hk' : k = row p 0 5 * row p 1 6 + row p 1 5 * row p 0 3 := by
    simp [k, K2, inverseData]
  have hk : 0 < k := by
    rw [hk']
    exact add_pos (mul_pos (hr 0 5) (hr 1 6)) (mul_pos (hr 1 5) (hr 0 3))
  have hlin : inverseLinear p 0 = leadingMinor p := by
    simp [inverseLinear, inverseData, leadingMinor, mul_comm]
  have hy : Y = leadingMinor p / k := by
    change inverseY p 0 = _
    unfold inverseY positiveRoot
    rw [hlin]
    change (leadingMinor p + Real.sqrt (leadingMinor p ^ 2 + 4 * inverseConstant p 0 * k)) /
      (2 * k) = _
    simp only [inverseConstant, zero_mul, mul_zero, add_zero, Real.sqrt_sq_eq_abs, abs_of_pos hm]
    field_simp [hk.ne']
    ring
  have hypos : 0 < Y := by rw [hy]; exact div_pos hm hk
  have hden : 0 < d := add_pos (hr 0 6) (mul_pos (hr 0 5) hypos)
  have hx : X = row p 0 3 * Y / d := by
    simp [X, d, Y, inverseX, inverseData]
  have hxpos : 0 < X := by rw [hx]; exact div_pos (mul_pos (hr 0 3) hypos) hden
  have hxrel : X * d = row p 0 3 * Y := (eq_div_iff hden.ne').mp hx
  have hyrel : Y * k = leadingMinor p := (eq_div_iff hk.ne').mp hy
  have hlead₁ : row p 0 3 * Y - row p 0 6 * X = row p 0 5 * X * Y := by
    dsimp only [d] at hxrel
    linear_combination -hxrel
  have hlead₂ : row p 1 3 * X - row p 1 6 * Y = row p 1 5 * X * Y := by
    apply (mul_left_cancel₀ hden.ne')
    dsimp only [d] at hxrel ⊢
    rw [hk'] at hyrel
    unfold leadingMinor at hyrel
    linear_combination (row p 1 3 - row p 1 5 * Y) * hxrel - Y * hyrel
  have hGpos : 0 < inverseResidual p 0 := by
    have hG := leading_residual_pos p hd hxpos hypos hlead₁ hlead₂
    unfold inverseResidual
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_sub, zero_add, sub_zero]
    dsimp only [X, Y] at hG
    nlinarith only [hG]
  have hYcont : ContinuousAt (inverseY p) 0 := by
    have hc : ContinuousAt (inverseConstant p) 0 := by
      unfold inverseConstant K0 inverseData
      fun_prop
    have hh : ContinuousAt (inverseLinear p) 0 := by
      unfold inverseLinear inverseData
      dsimp only
      fun_prop
    have hkCont : ContinuousAt (fun t => K2 (inverseData p t)) 0 := by
      unfold K2 inverseData
      fun_prop
    exact positiveRoot_continuousAt hc hh hkCont hk.ne'
  have hXcont : ContinuousAt (inverseX p) 0 := by
    have hn : ContinuousAt (fun t =>
        (inverseData p t).A * t + (inverseData p t).P * inverseY p t) 0 := by
      unfold inverseData
      fun_prop
    have hD : ContinuousAt (fun t => (inverseData p t).D + (inverseData p t).alpha * inverseY p t)
        0 := by unfold inverseData; fun_prop
    exact hn.div hD (by simpa [inverseData, d, Y] using hden.ne')
  have hGcont : ContinuousAt (inverseResidual p) 0 := by
    unfold inverseResidual
    fun_prop
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < inverseResidual p t :=
    hGcont.eventually (Ioi_mem_nhds hGpos)
  have hlarge : ∀ᶠ z : ℝ in atTop, 0 < inverseResidual p z⁻¹ :=
    tendsto_inv_atTop_zero.eventually hnear
  filter_upwards [hlarge, eventually_gt_atTop (0 : ℝ)] with z hz hzp
  rw [inverseResidual_eq p hp g (haxis ▸ hzp)] at hz
  exact (div_pos_iff_of_pos_right (pow_pos hzp 2)).mp hz

end ZeroOneCRNT.StabilityCeilingDenseSigns
