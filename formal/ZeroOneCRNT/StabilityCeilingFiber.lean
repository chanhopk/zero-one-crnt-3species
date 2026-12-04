module

public import ZeroOneCRNT.Reduction
public import Mathlib.Analysis.Real.Sqrt

set_option linter.style.header false

/-!
# The first two steady-state equations at a fixed third coordinate

The reduction and the root cases in §7.1 are pointwise in `z`. The positivity
of the two factors in the reconstruction of `x` is an explicit hypothesis.
-/

@[expose] public section

namespace ZeroOneCRNT.StabilityCeilingFiber

/-- The first two rows at one fixed value of the third coordinate. -/
structure Coefficients where
  A : ℝ
  P : ℝ
  D : ℝ
  alpha : ℝ
  C : ℝ
  Q : ℝ
  E : ℝ
  beta : ℝ

def ofCoeff21 (p : Coeff21) (z : ℝ) : Coefficients where
  A := row p 0 0 + row p 0 2 * z
  P := row p 0 1 + row p 0 3 * z
  D := row p 0 4 + row p 0 6 * z
  alpha := row p 0 5
  C := row p 1 0 + row p 1 2 * z
  Q := row p 1 1 + row p 1 3 * z
  E := row p 1 4 + row p 1 6 * z
  beta := row p 1 5

def xNumerator (c : Coefficients) (y : ℝ) : ℝ := c.A + c.P * y

def xDenominator (c : Coefficients) (y : ℝ) : ℝ := c.D + c.alpha * y

def first (c : Coefficients) (x y : ℝ) : ℝ := xNumerator c y - x * xDenominator c y

def second (c : Coefficients) (x y : ℝ) : ℝ := c.C + c.Q * x - y * (c.E + c.beta * x)

def K0 (c : Coefficients) : ℝ := c.C * c.D + c.Q * c.A

def H (c : Coefficients) : ℝ := c.C * c.alpha + c.Q * c.P - c.E * c.D - c.beta * c.A

def K2 (c : Coefficients) : ℝ := c.alpha * c.E + c.beta * c.P

def quadratic (k0 h k2 y : ℝ) : ℝ := k0 + h * y - k2 * y ^ 2

def clearedSecond (c : Coefficients) (y : ℝ) : ℝ := quadratic (K0 c) (H c) (K2 c) y

theorem xNumerator_ofCoeff21 (p : Coeff21) (y z : ℝ) :
    xNumerator (ofCoeff21 p z) y = N1 p y z := by
  simp only [xNumerator, ofCoeff21, N1, numeratorPoly, Bilinear.eval]
  ring

theorem xDenominator_ofCoeff21 (p : Coeff21) (y z : ℝ) :
    xDenominator (ofCoeff21 p z) y = D1 p y z := by
  simp only [xDenominator, ofCoeff21, D1, denominatorPoly, Bilinear.eval]
  ring

theorem first_ofCoeff21 (p : Coeff21) (x y z : ℝ) :
    first (ofCoeff21 p z) x y = coord (f21 p (x, y, z)) 0 := by
  rw [first_eq, first, xNumerator_ofCoeff21, xDenominator_ofCoeff21]

theorem second_ofCoeff21 (p : Coeff21) (x y z : ℝ) :
    second (ofCoeff21 p z) x y = coord (f21 p (x, y, z)) 1 := by
  rw [f21_eq_rows]
  simp [second, ofCoeff21, coord, rowEval, numerator, denominator]
  ring

theorem clearedSecond_ofCoeff21 (p : Coeff21) (y z : ℝ) :
    clearedSecond (ofCoeff21 p z) y = F2 p y z := by
  simp [clearedSecond, quadratic, K0, H, K2, ofCoeff21, F2, cleared, xFree, xLinear,
    D1, N1, denominatorPoly, numeratorPoly, Bilinear.eval]
  ring

theorem clearedSecond_eq (c : Coefficients) {x y : ℝ} (hf : first c x y = 0) :
    xDenominator c y * second c x y = clearedSecond c y := by
  have hx : xNumerator c y = x * xDenominator c y := sub_eq_zero.mp hf
  calc
    xDenominator c y * second c x y =
        xDenominator c y * (c.C - c.E * y) +
          (x * xDenominator c y) * (c.Q - c.beta * y) := by unfold second; ring
    _ = clearedSecond c y := by
      rw [← hx]
      unfold xDenominator xNumerator clearedSecond quadratic K0 H K2
      ring

/-- Solving the first equation and clearing its positive denominator gives
an exact correspondence for the two equations, independently of the third. -/
theorem positive_zeros_iff (c : Coefficients) {x y : ℝ} (hy : 0 < y)
    (hN : 0 < xNumerator c y) (hD : 0 < xDenominator c y) :
    (0 < x ∧ 0 < y ∧ first c x y = 0 ∧ second c x y = 0) ↔
      x = xNumerator c y / xDenominator c y ∧ clearedSecond c y = 0 := by
  constructor
  · rintro ⟨_, _, h1, h2⟩
    refine ⟨(eq_div_iff hD.ne').mpr (sub_eq_zero.mp h1).symm, ?_⟩
    rw [← clearedSecond_eq c h1, h2, mul_zero]
  · rintro ⟨hx, hF⟩
    have h1 : first c x y = 0 := sub_eq_zero.mpr ((eq_div_iff hD.ne').mp hx).symm
    have h2 : xDenominator c y * second c x y = 0 := (clearedSecond_eq c h1).trans hF
    exact ⟨hx.symm ▸ div_pos hN hD, hy, h1, (mul_eq_zero.mp h2).resolve_left hD.ne'⟩

def xyJacobian (c : Coefficients) (x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-xDenominator c y, c.P - c.alpha * x;
     c.Q - c.beta * y, -(c.E + c.beta * x)]

theorem xyJacobian_ofCoeff21 (p : Coeff21) (x y z : ℝ) :
    (J21 p (x, y, z)).submatrix Fin.castSucc Fin.castSucc =
      xyJacobian (ofCoeff21 p z) x y := by
  have h0 : Fin.castSucc (0 : Fin 2) = (0 : Species) := rfl
  have h1 : Fin.castSucc (1 : Fin 2) = (1 : Species) := rfl
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.submatrix, h0, h1, J21, Fin.sum_univ_succ, signed, consumes, present,
      reactantComplex, dMonomial, row, rowReactant, xyJacobian, ofCoeff21,
      xDenominator] <;> ring

theorem deriv_clearedSecond (c : Coefficients) (y : ℝ) :
    deriv (clearedSecond c) y = H c - 2 * K2 c * y := by
  have hlin : HasDerivAt (fun t : ℝ => K0 c + H c * t) (H c) y := by
    simpa using (((hasDerivAt_id y).const_mul (H c)).const_add (K0 c))
  have hsq : HasDerivAt (fun t : ℝ => K2 c * t ^ 2) (K2 c * (2 * y)) y := by
    simpa [pow_two, two_mul] using
      (((hasDerivAt_id y).fun_mul (hasDerivAt_id y)).const_mul (K2 c))
  change deriv (fun t : ℝ => K0 c + H c * t - K2 c * t ^ 2) y = _
  rw [(hlin.fun_sub hsq).deriv]
  ring

/-- The off-fiber correction terms vanish at a common zero of the two rows. -/
theorem det_xyJacobian (c : Coefficients) (x y : ℝ) :
    (xyJacobian c x y).det = -(H c - 2 * K2 c * y) +
      c.alpha * second c x y - c.beta * first c x y := by
  rw [xyJacobian, Matrix.det_fin_two_of]
  unfold H K2 second first xNumerator xDenominator
  ring

theorem det_xyJacobian_eq_neg_deriv (c : Coefficients) {x y : ℝ}
    (h1 : first c x y = 0) (h2 : second c x y = 0) :
    (xyJacobian c x y).det = -deriv (clearedSecond c) y := by
  rw [det_xyJacobian, deriv_clearedSecond, h1, h2]
  simp

/-- The leading two-by-two block of the original Jacobian at a common zero. -/
theorem det_block_eq_neg_deriv_F2 (p : Coeff21) (x y z : ℝ)
    (h1 : coord (f21 p (x, y, z)) 0 = 0) (h2 : coord (f21 p (x, y, z)) 1 = 0) :
    ((J21 p (x, y, z)).submatrix (Fin.castSucc : Fin 2 → Species) Fin.castSucc).det =
      -deriv (fun t => F2 p t z) y := by
  have hF : clearedSecond (ofCoeff21 p z) = fun t => F2 p t z :=
    funext fun t => clearedSecond_ofCoeff21 p t z
  rw [xyJacobian_ofCoeff21, ← hF]
  exact det_xyJacobian_eq_neg_deriv (ofCoeff21 p z)
    ((first_ofCoeff21 p x y z).trans h1) ((second_ofCoeff21 p x y z).trans h2)

/-- The larger root is positive and is the only positive root of the quadratic. -/
theorem positive_root_iff_of_pos {k0 h k2 y : ℝ} (hk0 : 0 < k0) (hk2 : 0 < k2) :
    (0 < y ∧ quadratic k0 h k2 y = 0) ↔
      y = (h + Real.sqrt (h ^ 2 + 4 * k0 * k2)) / (2 * k2) := by
  let s := Real.sqrt (h ^ 2 + 4 * k0 * k2)
  have hcross : 0 < 4 * k0 * k2 := mul_pos (mul_pos (by norm_num) hk0) hk2
  have hsq_lt : h ^ 2 < h ^ 2 + 4 * k0 * k2 := lt_add_of_pos_right _ hcross
  have hs2 : s ^ 2 = h ^ 2 + 4 * k0 * k2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg h) hcross.le)
  have hlt : h < s := Real.lt_sqrt_of_sq_lt hsq_lt
  have hneg_lt : -h < s := Real.lt_sqrt_of_sq_lt (by simpa only [neg_sq] using hsq_lt)
  have hden : 0 < 2 * k2 := mul_pos (by norm_num) hk2
  change (0 < y ∧ quadratic k0 h k2 y = 0) ↔ y = (h + s) / (2 * k2)
  constructor
  · rintro ⟨hy, hzero⟩
    have hright : 0 < 2 * k2 * y - h + s := by
      linarith only [hlt, mul_pos hden hy]
    have hfactor : (2 * k2 * y - h - s) * (2 * k2 * y - h + s) = 0 := by
      calc
        _ = -4 * k2 * quadratic k0 h k2 y + (h ^ 2 + 4 * k0 * k2 - s ^ 2) := by
          unfold quadratic
          ring
        _ = 0 := by rw [hzero, hs2]; ring
    have hleft := (mul_eq_zero.mp hfactor).resolve_right hright.ne'
    apply (eq_div_iff hden.ne').mpr
    nlinarith only [hleft]
  · intro hy
    have hmul := (eq_div_iff hden.ne').mp hy
    have he : 2 * k2 * y - h = s := by nlinarith only [hmul]
    have hscaled : 4 * k2 * quadratic k0 h k2 y = 0 := by
      calc
        _ = h ^ 2 + 4 * k0 * k2 - (2 * k2 * y - h) ^ 2 := by unfold quadratic; ring
        _ = 0 := by rw [he, hs2, sub_self]
    refine ⟨?_, (mul_eq_zero.mp hscaled).resolve_left (mul_pos (by norm_num) hk2).ne'⟩
    rw [hy]
    exact div_pos (by linarith only [hneg_lt]) hden

theorem slope_of_pos {k0 h k2 y : ℝ} (hk0 : 0 < k0) (hk2 : 0 < k2)
    (hy : 0 < y) (hzero : quadratic k0 h k2 y = 0) :
    h - 2 * k2 * y = -Real.sqrt (h ^ 2 + 4 * k0 * k2) := by
  have hden : 0 < 2 * k2 := mul_pos (by norm_num) hk2
  have hroot := (positive_root_iff_of_pos hk0 hk2).mp ⟨hy, hzero⟩
  have hmul := (eq_div_iff hden.ne').mp hroot
  nlinarith only [hmul]

theorem positive_root_iff_of_K0_zero {h k2 y : ℝ} (hk2 : 0 < k2) :
    (0 < y ∧ quadratic 0 h k2 y = 0) ↔ 0 < h ∧ y = h / k2 := by
  have hfactor : quadratic 0 h k2 y = y * (h - k2 * y) := by unfold quadratic; ring
  rw [hfactor]
  constructor
  · rintro ⟨hy, hp⟩
    have hm := sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left hy.ne')
    refine ⟨?_, (eq_div_iff hk2.ne').mpr ((mul_comm y k2).trans hm.symm)⟩
    rw [hm]
    exact mul_pos hk2 hy
  · rintro ⟨hh, hy⟩
    have hm := (eq_div_iff hk2.ne').mp hy
    refine ⟨hy.symm ▸ div_pos hh hk2, ?_⟩
    rw [mul_comm k2 y, hm, sub_self, mul_zero]

theorem positive_root_iff_of_K2_zero {k0 h y : ℝ} (hk0 : 0 < k0) :
    (0 < y ∧ quadratic k0 h 0 y = 0) ↔ h < 0 ∧ y = -k0 / h := by
  simp only [quadratic, zero_mul, sub_zero]
  constructor
  · rintro ⟨hy, hp⟩
    have hh : h < 0 := by
      by_contra! hnonneg
      linarith only [hk0, hp, mul_nonneg hnonneg hy.le]
    exact ⟨hh, (eq_div_iff hh.ne).mpr (by nlinarith only [hp])⟩
  · rintro ⟨hh, hy⟩
    have hm := (eq_div_iff hh.ne).mp hy
    exact ⟨hy.symm ▸ div_pos_of_neg_of_neg (neg_lt_zero.mpr hk0) hh,
      by nlinarith only [hm]⟩

theorem positive_root_iff_of_K0_K2_zero {h y : ℝ} :
    (0 < y ∧ quadratic 0 h 0 y = 0) ↔ 0 < y ∧ h = 0 := by
  simp only [quadratic, zero_add, zero_mul, sub_zero]
  constructor
  · rintro ⟨hy, hp⟩
    exact ⟨hy, (mul_eq_zero.mp hp).resolve_right hy.ne'⟩
  · rintro ⟨hy, rfl⟩
    exact ⟨hy, zero_mul y⟩

/-- Every nonexceptional positive root has negative slope. -/
theorem slope_neg_of_positive_root {k0 h k2 y : ℝ} (hk0 : 0 ≤ k0) (hk2 : 0 ≤ k2)
    (hpos : 0 < k0 ∨ 0 < k2) (hy : 0 < y) (hzero : quadratic k0 h k2 y = 0) :
    h - 2 * k2 * y < 0 := by
  have hsum : 0 < k0 + k2 * y ^ 2 := by
    rcases hpos with h₀ | h₂
    · exact add_pos_of_pos_of_nonneg h₀ (mul_nonneg hk2 (sq_nonneg y))
    · exact add_pos_of_nonneg_of_pos hk0 (mul_pos h₂ (pow_pos hy 2))
  have hprod : y * (h - 2 * k2 * y) < 0 := by
    unfold quadratic at hzero
    nlinarith only [hsum, hzero]
  by_contra! hnonneg
  exact (not_lt_of_ge (mul_nonneg hy.le hnonneg)) hprod

theorem det_xyJacobian_pos_of_common_zero (c : Coefficients) {x y : ℝ}
    (hk0 : 0 ≤ K0 c) (hk2 : 0 ≤ K2 c) (hpos : 0 < K0 c ∨ 0 < K2 c)
    (hy : 0 < y) (h1 : first c x y = 0) (h2 : second c x y = 0) :
    0 < (xyJacobian c x y).det := by
  have hF : clearedSecond c y = 0 := by rw [← clearedSecond_eq c h1, h2, mul_zero]
  rw [det_xyJacobian_eq_neg_deriv c h1 h2, deriv_clearedSecond]
  exact neg_pos.mpr (slope_neg_of_positive_root hk0 hk2 hpos hy hF)

/-- At a descending root of an upward-opening parabola, the other root is
strictly larger and has strictly positive derivative. -/
theorem exists_other_simple_root {a b c y : ℝ} (ha : 0 < a)
    (hzero : a * y ^ 2 + b * y + c = 0) (hslope : 2 * a * y + b < 0) :
    ∃ v, y < v ∧ a * v ^ 2 + b * v + c = 0 ∧ 0 < 2 * a * v + b := by
  let v := -b / a - y
  have hsum : a * (v + y) + b = 0 := by
    dsimp [v]
    field_simp [ha.ne']; ring
  have hslope' : 0 < 2 * a * v + b := by linarith only [hsum, hslope]
  have hlt : y < v := by
    by_contra! hle
    have hprod := mul_nonpos_of_nonneg_of_nonpos ha.le (sub_nonpos.mpr hle)
    linarith only [hprod, hslope, hslope']
  have hv : a * v ^ 2 + b * v + c = 0 := by
    calc
      _ = a * y ^ 2 + b * y + c + (v - y) * (a * (v + y) + b) := by ring
      _ = 0 := by rw [hzero, hsum, mul_zero, add_zero]
  exact ⟨v, hlt, hv, hslope'⟩

/-- The two linear fiber slopes cannot have opposite signs. The weight is
`D(z) / z`, and both the constant term and the weighted slope are nonincreasing. -/
theorem linear_fiber_slope_mul_nonneg {y₁ y₂ b₁ b₂ c₁ c₂ w₁ w₂ : ℝ}
    (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (h₁ : b₁ * y₁ + c₁ = 0) (h₂ : b₂ * y₂ + c₂ = 0)
    (hc : c₂ ≤ c₁) (hb : w₂ * b₂ ≤ w₁ * b₁) : 0 ≤ b₁ * b₂ := by
  by_contra! h
  rcases mul_neg_iff.mp h with ⟨hb₁, hb₂⟩ | ⟨hb₁, hb₂⟩
  · linarith only [h₁, h₂, hc, mul_pos hb₁ hy₁, mul_neg_of_neg_of_pos hb₂ hy₂]
  · linarith only [hb, mul_neg_of_pos_of_neg hw₁ hb₁, mul_pos hw₂ hb₂]

/-- The physical linear coefficient on the branch `x = (P / D) * y`. -/
noncomputable def fiberLinearCoeff (d₀ d₁ p₀ p₁ c₁ c₂ c₅ c₆ z : ℝ) : ℝ :=
  c₂ - c₆ * z + (c₁ - c₅ * z) * ((p₀ + p₁ * z) / (d₀ + d₁ * z))

/-- Verification of the second monotonicity inequality used on exceptional fibers. -/
theorem weighted_fiber_linearCoeff_antitone {d₀ d₁ p₀ p₁ c₁ c₂ c₅ c₆ z₁ z₂ : ℝ}
    (hz₁ : 0 < z₁) (hz : z₁ ≤ z₂)
    (hdz₁ : 0 < d₀ + d₁ * z₁) (hdz₂ : 0 < d₀ + d₁ * z₂)
    (hconst : 0 ≤ c₂ * d₀ + c₁ * p₀) (hquad : 0 ≤ c₆ * d₁ + c₅ * p₁) :
    (d₀ + d₁ * z₂) / z₂ * fiberLinearCoeff d₀ d₁ p₀ p₁ c₁ c₂ c₅ c₆ z₂ ≤
      (d₀ + d₁ * z₁) / z₁ * fiberLinearCoeff d₀ d₁ p₀ p₁ c₁ c₂ c₅ c₆ z₁ := by
  have hform (z : ℝ) (hz : 0 < z) (hdz : 0 < d₀ + d₁ * z) :
      (d₀ + d₁ * z) / z * fiberLinearCoeff d₀ d₁ p₀ p₁ c₁ c₂ c₅ c₆ z =
        (c₂ * d₀ + c₁ * p₀) / z + (c₂ * d₁ + c₁ * p₁ - c₆ * d₀ - c₅ * p₀) -
          (c₆ * d₁ + c₅ * p₁) * z := by
    unfold fiberLinearCoeff
    field_simp [hz.ne', hdz.ne']; ring
  rw [hform z₁ hz₁ hdz₁, hform z₂ (hz₁.trans_le hz) hdz₂]
  have hrecip := div_le_div_of_nonneg_left hconst hz₁ hz
  have hlinear := mul_le_mul_of_nonneg_left hz hquad
  linarith only [hrecip, hlinear]

/-- In the split-fiber case both regular determinants have opposite signs.
Each polynomial has one simple positive root. The quadratic coefficients have
the form `c₃` times a strictly positive factor. -/
theorem split_fiber_det_mul_neg {y₁ y₂ c₃ q₁ q₂ b₁ b₂ c₁ c₂ w₁ w₂ d₁ d₂ : ℝ}
    (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hc₃ : 0 ≤ c₃) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (h₁ : (c₃ * q₁) * y₁ ^ 2 + b₁ * y₁ + c₁ = 0)
    (h₂ : (c₃ * q₂) * y₂ ^ 2 + b₂ * y₂ + c₂ = 0)
    (huniq₁ : ∀ v, 0 < v → (c₃ * q₁) * v ^ 2 + b₁ * v + c₁ = 0 →
      2 * (c₃ * q₁) * v + b₁ ≠ 0 → v = y₁)
    (huniq₂ : ∀ v, 0 < v → (c₃ * q₂) * v ^ 2 + b₂ * v + c₂ = 0 →
      2 * (c₃ * q₂) * v + b₂ ≠ 0 → v = y₂)
    (hs₁ : 2 * (c₃ * q₁) * y₁ + b₁ ≠ 0) (hs₂ : 2 * (c₃ * q₂) * y₂ + b₂ ≠ 0)
    (hc : c₂ ≤ c₁) (hb : w₂ * b₂ ≤ w₁ * b₁) (hd : d₁ * d₂ < 0) :
    (d₁ * (2 * (c₃ * q₁) * y₁ + b₁)) * (d₂ * (2 * (c₃ * q₂) * y₂ + b₂)) < 0 := by
  have hs : 0 < (2 * (c₃ * q₁) * y₁ + b₁) * (2 * (c₃ * q₂) * y₂ + b₂) := by
    by_contra! h
    have hneg := lt_of_le_of_ne h (mul_ne_zero hs₁ hs₂)
    have hc₃zero : c₃ = 0 := by
      by_contra hne
      have hpos := lt_of_le_of_ne hc₃ (Ne.symm hne)
      rcases mul_neg_iff.mp hneg with ⟨_, hs₂neg⟩ | ⟨hs₁neg, _⟩
      · obtain ⟨v, hv, hz, hslope⟩ := exists_other_simple_root (mul_pos hpos hq₂) h₂ hs₂neg
        exact hv.ne (huniq₂ v (hy₂.trans hv) hz hslope.ne').symm
      · obtain ⟨v, hv, hz, hslope⟩ := exists_other_simple_root (mul_pos hpos hq₁) h₁ hs₁neg
        exact hv.ne (huniq₁ v (hy₁.trans hv) hz hslope.ne').symm
    subst c₃
    simp only [zero_mul, mul_zero, zero_add] at h₁ h₂ hneg
    exact (not_lt_of_ge (linear_fiber_slope_mul_nonneg hy₁ hy₂ hw₁ hw₂ h₁ h₂ hc hb)) hneg
  calc
    _ = (d₁ * d₂) * ((2 * (c₃ * q₁) * y₁ + b₁) * (2 * (c₃ * q₂) * y₂ + b₂)) := by ring
    _ < 0 := mul_neg_of_neg_of_pos hd hs

/-- On exceptional fibers, the Schur identity gives the physical determinant
as the product of the vertical and in-fiber derivatives times a positive factor. -/
theorem exceptional_det (p : Coeff21) (x y z : ℝ) (H : ℝ → ℝ) {h' slope : ℝ}
    (hD : D1 p y z ≠ 0) (hx : x = solveX p y z)
    (hH : H z = 0) (hF₃ : F3 p y z = 0)
    (hex : ∀ s t, F2 p s t = s * H t) (hH' : HasDerivAt H h' z)
    (hSlope : HasDerivAt (fun t => F3 p t z) slope y) :
    detJ21 p (x, y, z) = y * h' * slope / D1 p y z := by
  have h20 : J_F p y z 0 0 = 0 := by
    have hd : HasDerivAt (fun t => F2 p t z) (J_F p y z 0 0) y := J_F_hasDerivAt p y z 0 0
    rw [show (fun t => F2 p t z) = fun _ => 0 from funext fun t => by rw [hex, hH, mul_zero]] at hd
    exact hd.unique (hasDerivAt_const y 0)
  have h21 : J_F p y z 0 1 = y * h' := by
    have hd : HasDerivAt (fun t => F2 p y t) (J_F p y z 0 1) z := J_F_hasDerivAt p y z 0 1
    rw [show (fun t => F2 p y t) = fun t => y * H t from funext fun t => hex y t] at hd
    exact hd.unique (hH'.const_mul y)
  have h30 : J_F p y z 1 0 = slope := (J_F_hasDerivAt p y z 1 0).unique hSlope
  have hF₂ : F2 p y z = 0 := by rw [hex, hH, mul_zero]
  rw [schur_jacobian p x y z hD hx hF₂ hF₃, detJ_F, Matrix.det_fin_two, h20, h21, h30]
  ring

/-- At the two distinct simple roots of a quadratic the slopes have opposite signs. -/
theorem quadratic_root_slopes_mul_neg {a b c z₁ z₂ : ℝ} (hz : z₁ < z₂)
    (h₁ : a * z₁ ^ 2 + b * z₁ + c = 0) (h₂ : a * z₂ ^ 2 + b * z₂ + c = 0)
    (hs : 2 * a * z₁ + b ≠ 0) : (2 * a * z₁ + b) * (2 * a * z₂ + b) < 0 := by
  have hprod : (z₂ - z₁) * (a * (z₁ + z₂) + b) = 0 := by
    calc
      _ = (a * z₂ ^ 2 + b * z₂ + c) - (a * z₁ ^ 2 + b * z₁ + c) := by ring
      _ = 0 := by rw [h₁, h₂, sub_self]
  have hsum := (mul_eq_zero.mp hprod).resolve_left (sub_pos.mpr hz).ne'
  have hopp : 2 * a * z₂ + b = -(2 * a * z₁ + b) := by linarith only [hsum]
  rw [hopp]
  nlinarith only [sq_pos_of_ne_zero hs]

end ZeroOneCRNT.StabilityCeilingFiber
