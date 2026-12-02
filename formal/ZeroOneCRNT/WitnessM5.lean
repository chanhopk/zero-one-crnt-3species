module

public import ZeroOneCRNT.Cone42
import Mathlib.Analysis.Polynomial.Order
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.LinearCombination

set_option linter.style.header false

/-! An integer-rate system with five nondegenerate positive steady states.
All enclosure endpoints are rational and the root existence proofs use IVT. -/

@[expose] public section

open Polynomial

namespace ZeroOneCRNT

/-- The sum of the three order-two principal minors. -/
def principalMinors₂ {R : Type*} [Add R] [Sub R] [Mul R] (J : Matrix Species Species R) : R :=
  (J 0 0 * J 1 1 - J 0 1 * J 1 0) + (J 0 0 * J 2 2 - J 0 2 * J 2 0) +
    (J 1 1 * J 2 2 - J 1 2 * J 2 1)

def rhA1 (J : Matrix Species Species ℝ) : ℝ := -J.trace

def rhA2 (J : Matrix Species Species ℝ) : ℝ := principalMinors₂ J

noncomputable def rhA3 (J : Matrix Species Species ℝ) : ℝ := -J.det

def RouthHurwitzStable (J : Matrix Species Species ℝ) : Prop :=
  0 < rhA1 J ∧ 0 < rhA2 J ∧ 0 < rhA3 J ∧ rhA3 J < rhA1 J * rhA2 J

theorem charpoly_routhHurwitz (J : Matrix Species Species ℝ) :
    J.charpoly = X ^ 3 + C (rhA1 J) * X ^ 2 + C (rhA2 J) * X + C (rhA3 J) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp [rhA1, Matrix.trace, Fin.sum_univ_succ, rhA2, rhA3, principalMinors₂, Matrix.det_fin_three]
  ring

/-- The cubic inequalities force every complex characteristic root into the open left half-plane. -/
theorem routhHurwitz_charpoly_root_re_neg (J : Matrix Species Species ℝ)
    (h : RouthHurwitzStable J) (w : ℂ) (hw : J.charpoly.eval₂ Complex.ofRealHom w = 0) :
    w.re < 0 := by
  let a := rhA1 J
  let b := rhA2 J
  let c := rhA3 J
  obtain ⟨ha, hb, hc, hab⟩ : 0 < a ∧ 0 < b ∧ 0 < c ∧ c < a * b := h
  have hw' : w ^ 3 + (a : ℂ) * w ^ 2 + (b : ℂ) * w + (c : ℂ) = 0 := by
    simpa only [charpoly_routhHurwitz, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C,
      Complex.ofRealHom_eq_coe] using hw
  have hre := congrArg Complex.re hw'
  have him := congrArg Complex.im hw'
  simp only [pow_succ, pow_zero, one_mul, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.zero_im]
    at hre him
  have hr : w.re ^ 3 - 3 * w.re * w.im ^ 2 + a * (w.re ^ 2 - w.im ^ 2) + b * w.re + c = 0 := by
    linear_combination hre
  have hi : w.im * (3 * w.re ^ 2 - w.im ^ 2 + 2 * a * w.re + b) = 0 := by
    linear_combination him
  by_contra! hRe
  by_cases hIm : w.im = 0
  · rw [hIm, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero, sub_zero] at hr
    have h₁ := pow_nonneg hRe 3
    have h₂ := mul_nonneg ha.le (sq_nonneg w.re)
    have h₃ := mul_nonneg hb.le hRe
    linarith only [hr, h₁, h₂, h₃, hc]
  · have hi' := (mul_eq_zero.mp hi).resolve_left hIm
    have hm : 8 * w.re ^ 3 + 8 * a * w.re ^ 2 + 2 * (a ^ 2 + b) * w.re + (a * b - c) = 0 := by
      linear_combination -hr + (3 * w.re + a) * hi'
    have h₁ := mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) (pow_nonneg hRe 3)
    have h₂ := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) ha.le) (sq_nonneg w.re)
    have h₃ := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      (add_nonneg (sq_nonneg a) hb.le)) hRe
    linarith only [hm, h₁, h₂, h₃, hab]

private theorem det_neg_of_charpoly_root_re_neg (J : Matrix Species Species ℝ)
    (h : ∀ w : ℂ, J.charpoly.eval₂ Complex.ofRealHom w = 0 → w.re < 0) : J.det < 0 := by
  have hroots (x : ℝ) (hx : J.charpoly.IsRoot x) : x < 0 := by
    apply h (x : ℂ)
    rw [show (x : ℂ) = Complex.ofRealHom x from rfl, eval₂_hom, hx, map_zero]
  have hzero := Polynomial.zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg
    hroots (by simp [J.charpoly_monic.leadingCoeff])
  simpa [charpoly_routhHurwitz, rhA3] using hzero

private theorem routhHurwitz_of_charpoly_eq {J M : Matrix Species Species ℝ}
    (h : J.charpoly = M.charpoly) : RouthHurwitzStable J ↔ RouthHurwitzStable M := by
  have h₁ := congrArg (fun P : ℝ[X] => P.coeff 2) h
  have h₂ := congrArg (fun P : ℝ[X] => P.coeff 1) h
  have h₃ := congrArg (fun P : ℝ[X] => P.coeff 0) h
  simp [charpoly_routhHurwitz, coeff_X_pow] at h₁ h₂ h₃
  simp only [RouthHurwitzStable, h₁, h₂, h₃]

private theorem abs_mul_le_one {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |a * b| ≤ 1 := by
  rw [abs_mul]
  simpa using mul_le_mul ha hb (abs_nonneg b) (zero_le_one : (0 : ℝ) ≤ 1)

private theorem routhHurwitz_of_bounded_rows
    (d : Species → ℝ) (r M : Matrix Species Species ℝ)
    (hd : ∀ i, 0 < d i) (hr : ∀ i j, |r i j| ≤ 1)
    (hM : ∀ i j, M i j = d i * (if i = j then -1 else r i j))
    (hdet : M.det < 0) : RouthHurwitzStable M := by
  let q01 := d 0 * d 1 * (1 - r 0 1 * r 1 0)
  let q02 := d 0 * d 2 * (1 - r 0 2 * r 2 0)
  let q12 := d 1 * d 2 * (1 - r 1 2 * r 2 1)
  let T := r 0 1 * r 1 2 * r 2 0 + r 0 2 * r 2 1 * r 1 0
  have hpair (i j : Species) : 0 ≤ d i * d j * (1 - r i j * r j i) :=
    mul_nonneg (mul_nonneg (hd i).le (hd j).le)
      (sub_nonneg.mpr (abs_le.mp (abs_mul_le_one (hr i j) (hr j i))).2)
  have hT : 0 ≤ 2 + T := by
    have h₁ := (abs_le.mp (abs_mul_le_one (abs_mul_le_one (hr 0 1) (hr 1 2)) (hr 2 0))).1
    have h₂ := (abs_le.mp (abs_mul_le_one (abs_mul_le_one (hr 0 2) (hr 2 1)) (hr 1 0))).1
    dsimp only [T]
    linarith only [h₁, h₂]
  have h₁ : rhA1 M = d 0 + d 1 + d 2 := by
    simp [rhA1, Matrix.trace, Fin.sum_univ_succ, hM]
    ring
  have h₂ : rhA2 M = q01 + q02 + q12 := by
    simp [rhA2, principalMinors₂, hM, q01, q02, q12]
    ring
  have hmargin : rhA1 M * rhA2 M - rhA3 M =
      d 0 * d 1 * d 2 * (2 + T) + (d 0 + d 1) * q01 +
        (d 0 + d 2) * q02 + (d 1 + d 2) * q12 := by
    rw [h₁, h₂]
    simp [rhA3, Matrix.det_fin_three, hM, q01, q02, q12, T]
    ring
  have ha : 0 < rhA1 M := h₁ ▸ add_pos (add_pos (hd 0) (hd 1)) (hd 2)
  have hc : 0 < rhA3 M := neg_pos.mpr hdet
  have hcycle : 0 ≤ d 0 * d 1 * d 2 * (2 + T) :=
    mul_nonneg (mul_nonneg (mul_nonneg (hd 0).le (hd 1).le) (hd 2).le) hT
  have w01 := add_pos (hd 0) (hd 1)
  have w02 := add_pos (hd 0) (hd 2)
  have w12 := add_pos (hd 1) (hd 2)
  have h01 := mul_nonneg w01.le (hpair 0 1)
  have h02 := mul_nonneg w02.le (hpair 0 2)
  have h12 := mul_nonneg w12.le (hpair 1 2)
  have hab : 0 < rhA1 M * rhA2 M := by
    linarith only [hmargin, hcycle, h01, h02, h12, hc]
  have hb : 0 < rhA2 M := (mul_pos_iff_of_pos_left ha).mp hab
  refine ⟨ha, hb, hc, ?_⟩
  have hq : 0 < q01 ∨ 0 < q02 ∨ 0 < q12 := by
    by_contra! hn
    linarith only [h₂, hb, hn.1, hn.2.1, hn.2.2]
  rcases hq with hq | hq | hq
  · linarith only [hmargin, hcycle, mul_pos w01 hq, h02, h12]
  · linarith only [hmargin, hcycle, h01, mul_pos w02 hq, h12]
  · linarith only [hmargin, hcycle, h01, h02, mul_pos w12 hq]

private noncomputable def jacobianGroupSum (p : Coeff21) (u : State)
    (i j : Species) (b : Bool) : ℝ :=
  ∑ r, if consumes i r = b ∧ consumes j r then p.coeff i r * monomial r u else 0

private theorem jacobianGroupSum_bounds (p : Coeff21) {u : State} (hu : Positive u)
    (i j : Species) (b : Bool) :
    0 ≤ jacobianGroupSum p u i j b ∧ jacobianGroupSum p u i j b ≤ groupSum p u i b := by
  have hn (r : Reactant) : 0 ≤ p.coeff i r * monomial r u := by
    apply mul_nonneg (p.nonneg i r)
    rw [monomial_eq_mass_action]
    exact Finset.prod_nonneg fun j _ => by
      split
      · exact ((positive_iff_coord u).mp hu j).le
      · exact zero_le_one
  constructor
  · exact Finset.sum_nonneg fun r _ => by split <;> simp [hn]
  · exact Finset.sum_le_sum fun r _ => by
      split
      next h => rw [ite_eq_left h.1]
      next => split <;> first | exact hn r | exact le_rfl

private theorem jacobian_mul_coord (p : Coeff21) (u : State) (i j : Species) :
    J21 p u i j * coord u j =
      jacobianGroupSum p u i j false - jacobianGroupSum p u i j true := by
  have hd (r : Reactant) :
      dMonomial r u j * coord u j = if consumes j r then monomial r u else 0 := by
    fin_cases r <;> fin_cases j <;>
      simp [dMonomial, coord, consumes, present, reactantComplex, monomial, mul_comm]
  simp only [J21, Finset.sum_mul, jacobianGroupSum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro r _
  rw [mul_assoc, hd]
  cases hi : consumes i r <;> cases hj : consumes j r <;> simp [signed, *]

/-- At every positive steady state of a quadratic zero-one field, a negative
Jacobian determinant implies all four strict cubic Routh–Hurwitz inequalities. -/
theorem neg_det_implies_routhHurwitz (p : Coeff21) (u : State)
    (hu : IsPosSS21 p u) (hdet : (J21 p u).det < 0) : RouthHurwitzStable (J21 p u) := by
  let s := coord u
  let d i := negativeSum p u i / s i
  let r (i j : Species) := if i = j then 0 else J21 p u i j * s j / negativeSum p u i
  let S := Matrix.diagonal s
  let S_inv := Matrix.diagonal (fun i => (s i)⁻¹)
  let M := S_inv * J21 p u * S
  have hs := (positive_iff_coord u).mp hu.1
  have hsum := nondeg_pos_ss_implies_pos_sums p u ⟨hu, hdet.ne⟩
  have hr (i j : Species) : |r i j| ≤ 1 := by
    by_cases hij : i = j
    · simp [r, hij]
    rw [show r i j = J21 p u i j * s j / negativeSum p u i by simp [r, hij]]
    have hp := jacobianGroupSum_bounds p hu.1 i j false
    have hn := jacobianGroupSum_bounds p hu.1 i j true
    have hp' : jacobianGroupSum p u i j false ≤ negativeSum p u i :=
      (hsum i).2.2 ▸ (show jacobianGroupSum p u i j false ≤ positiveSum p u i from hp.2)
    have hn' : jacobianGroupSum p u i j true ≤ negativeSum p u i := hn.2
    change |J21 p u i j * coord u j / negativeSum p u i| ≤ 1
    rw [abs_div, abs_of_pos (hsum i).2.1, div_le_iff₀ (hsum i).2.1, one_mul,
      jacobian_mul_coord, abs_le]
    exact ⟨by linarith only [hp.1, hn'], by linarith only [hp', hn.1]⟩
  have hdiag (i : Species) : J21 p u i i * s i = -negativeSum p u i := by
    rw [jacobian_mul_coord]
    simp [jacobianGroupSum, negativeSum, groupSum]
  have hM (i j : Species) : M i j = d i * (if i = j then -1 else r i j) := by
    simp only [M, S, S_inv, Matrix.mul_diagonal, Matrix.diagonal_mul]
    rcases eq_or_ne i j with rfl | hij
    · rw [ite_eq_left rfl, mul_assoc, hdiag]
      simp [d, div_eq_mul_inv, mul_comm]
    · simp only [d, r, ite_eq_right hij]
      field_simp [(hs i).ne', (hsum i).2.1.ne']
  have hS : S * S_inv = 1 := by
    change Matrix.diagonal s * Matrix.diagonal (fun i => (s i)⁻¹) = 1
    rw [Matrix.diagonal_mul_diagonal']
    have h : (fun i => s i * (s i)⁻¹) = fun _ => 1 := by
      funext i
      exact mul_inv_cancel₀ (hs i).ne'
    rw [h, Matrix.diagonal_one]
  have hchar : M.charpoly = (J21 p u).charpoly := by
    change (S_inv * J21 p u * S).charpoly = (J21 p u).charpoly
    rw [Matrix.charpoly_mul_comm, ← mul_assoc, hS, one_mul]
  have hdetM : M.det < 0 := by
    rwa [Matrix.det_eq_sign_charpoly_coeff M, hchar, ← Matrix.det_eq_sign_charpoly_coeff]
  exact (routhHurwitz_of_charpoly_eq hchar).mp
    (routhHurwitz_of_bounded_rows d r M (fun i => div_pos (hsum i).2.1 (hs i)) hr hM hdetM)

theorem neg_det_implies_charpoly_root_re_neg (p : Coeff21) (u : State)
    (hu : IsPosSS21 p u) (hdet : (J21 p u).det < 0)
    (w : ℂ) (hw : (J21 p u).charpoly.eval₂ Complex.ofRealHom w = 0) : w.re < 0 :=
  routhHurwitz_charpoly_root_re_neg _ (neg_det_implies_routhHurwitz p u hu hdet) w hw

theorem det_neg_iff_charpoly_root_re_neg (p : Coeff21) (u : State) (hu : IsPosSS21 p u) :
    (J21 p u).det < 0 ↔
      ∀ w : ℂ, (J21 p u).charpoly.eval₂ Complex.ofRealHom w = 0 → w.re < 0 :=
  ⟨neg_det_implies_charpoly_root_re_neg p u hu, det_neg_of_charpoly_root_re_neg _⟩

/-- A closed enclosure in the reals, stored with exact rational endpoints. -/
structure RatInterval where
  lo : ℚ
  hi : ℚ

namespace RatInterval

def Contains (b : RatInterval) (x : ℝ) : Prop := (b.lo : ℝ) ≤ x ∧ x ≤ (b.hi : ℝ)

def point (q : ℚ) : RatInterval := ⟨q, q⟩

def add (a b : RatInterval) : RatInterval := ⟨a.lo + b.lo, a.hi + b.hi⟩

def sub (a b : RatInterval) : RatInterval := ⟨a.lo - b.hi, a.hi - b.lo⟩

def neg (a : RatInterval) : RatInterval := ⟨-a.hi, -a.lo⟩

def mul (a b : RatInterval) : RatInterval :=
  ⟨min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi)),
   max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi))⟩

theorem contains_point (q : ℚ) : (point q).Contains (q : ℝ) := ⟨le_rfl, le_rfl⟩

theorem contains_add {a b : RatInterval} {x y : ℝ}
    (hx : a.Contains x) (hy : b.Contains y) : (a.add b).Contains (x + y) := by
  simpa only [Contains, add, Rat.cast_add] using
    ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

theorem contains_sub {a b : RatInterval} {x y : ℝ}
    (hx : a.Contains x) (hy : b.Contains y) : (a.sub b).Contains (x - y) := by
  simpa only [Contains, sub, Rat.cast_sub] using
    ⟨sub_le_sub hx.1 hy.2, sub_le_sub hx.2 hy.1⟩

theorem contains_neg {a : RatInterval} {x : ℝ} (hx : a.Contains x) :
    a.neg.Contains (-x) := by
  simpa only [Contains, neg, Rat.cast_neg] using
    ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩

private theorem scale_bounds {l h x : ℝ} (hl : l ≤ x) (hh : x ≤ h) (c : ℝ) :
    min (c * l) (c * h) ≤ c * x ∧ c * x ≤ max (c * l) (c * h) := by
  rcases le_total 0 c with hc | hc
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hl hc),
      (mul_le_mul_of_nonneg_left hh hc).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hh hc),
      (mul_le_mul_of_nonpos_left hl hc).trans (le_max_left _ _)⟩

theorem contains_mul {a b : RatInterval} {x y : ℝ}
    (hx : a.Contains x) (hy : b.Contains y) : (a.mul b).Contains (x * y) := by
  have hlo := scale_bounds hy.1 hy.2 (a.lo : ℝ)
  have hhi := scale_bounds hy.1 hy.2 (a.hi : ℝ)
  have h := scale_bounds hx.1 hx.2 y
  simp only [Contains, mul, Rat.cast_min, Rat.cast_max, Rat.cast_mul]
  rw [mul_comm x y]
  rw [mul_comm y (a.lo : ℝ), mul_comm y (a.hi : ℝ)] at h
  exact ⟨(min_le_min hlo.1 hhi.1).trans h.1, h.2.trans (max_le_max hlo.2 hhi.2)⟩

theorem positive {b : RatInterval} {x : ℝ} (hx : b.Contains x) (h : 0 < b.lo) : 0 < x :=
  (Rat.cast_pos.mpr h).trans_le hx.1

theorem negative {b : RatInterval} {x : ℝ} (hx : b.Contains x) (h : b.hi < 0) : x < 0 :=
  hx.2.trans_lt (Rat.cast_lt_zero.mpr h)

/-- Rational polynomial expressions with a compositional enclosure proof. -/
inductive Expr (ι : Type)
  | var (i : ι)
  | const (q : ℚ)
  | sum (a b : Expr ι)
  | diff (a b : Expr ι)
  | prod (a b : Expr ι)
  | opp (a : Expr ι)

namespace Expr

variable {ι : Type}

instance : Add (Expr ι) := ⟨.sum⟩
instance : Sub (Expr ι) := ⟨.diff⟩
instance : Mul (Expr ι) := ⟨.prod⟩
instance : Neg (Expr ι) := ⟨.opp⟩

noncomputable def eval (v : ι → ℝ) : Expr ι → ℝ
  | .var i => v i
  | .const q => q
  | .sum a b => eval v a + eval v b
  | .diff a b => eval v a - eval v b
  | .prod a b => eval v a * eval v b
  | .opp a => -eval v a

def bounds (v : ι → RatInterval) : Expr ι → RatInterval
  | .var i => v i
  | .const q => point q
  | .sum a b => (bounds v a).add (bounds v b)
  | .diff a b => (bounds v a).sub (bounds v b)
  | .prod a b => (bounds v a).mul (bounds v b)
  | .opp a => (bounds v a).neg

theorem bounds_sound (v : ι → ℝ) (b : ι → RatInterval) (h : ∀ i, (b i).Contains (v i))
    (e : Expr ι) : (bounds b e).Contains (eval v e) := by
  induction e with
  | var i => exact h i
  | const q => exact contains_point q
  | sum _ _ ha hb => exact contains_add ha hb
  | diff _ _ ha hb => exact contains_sub ha hb
  | prod _ _ ha hb => exact contains_mul ha hb
  | opp _ ha => exact contains_neg ha

@[simp] theorem eval_var (v : ι → ℝ) (i : ι) : eval v (.var i) = v i := rfl
@[simp] theorem eval_const (v : ι → ℝ) (q : ℚ) : eval v (.const q) = q := rfl
@[simp] theorem eval_add (v : ι → ℝ) (a b : Expr ι) : eval v (a + b) = eval v a + eval v b := rfl
@[simp] theorem eval_sub (v : ι → ℝ) (a b : Expr ι) : eval v (a - b) = eval v a - eval v b := rfl
@[simp] theorem eval_mul (v : ι → ℝ) (a b : Expr ι) : eval v (a * b) = eval v a * eval v b := rfl
@[simp] theorem eval_neg (v : ι → ℝ) (a : Expr ι) : eval v (-a) = -eval v a := rfl

end Expr
end RatInterval

open RatInterval

/-- Coefficient magnitudes in reactant order ∅, A, B, C, AB, AC, BC. -/
def witnessCoeff : Coeff21 where
  coeff := ![![25, 1829, 1864, 25, 146, 25, 86],
    ![3, 3, 1155, 7, 3, 1987, 842], ![2, 2, 1722, 81, 273, 2, 1916]]
  nonneg i r := by fin_cases i <;> fin_cases r <;> norm_num

theorem witnessCone42_violations :
    row witnessCoeff 0 6 + row witnessCoeff 2 5 < row witnessCoeff 1 3 ∧
    row witnessCoeff 0 5 + row witnessCoeff 1 5 < row witnessCoeff 2 3 := by
  norm_num [row, rowReactant, witnessCoeff]

theorem witnessCoeff_not_inCone42 : ¬ InCone42 witnessCoeff :=
  fun h => (not_le_of_gt witnessCone42_violations.1) h.2.1

theorem witness_f21 (x y z : ℝ) :
    f21 witnessCoeff (x, y, z) =
      (25 + 1864 * y + 25 * z + 86 * y * z - x * (1829 + 146 * y + 25 * z),
       3 + 3 * x + 7 * z + 1987 * x * z - y * (1155 + 3 * x + 842 * z),
       2 + 2 * x + 1722 * y + 273 * x * y - z * (81 + 2 * x + 1916 * y)) := by
  rw [f21_eq_rows]
  rfl

/-- Quartic factor of the eliminant in z for the four roots below 1. -/
def witnessQuartic (z : ℝ) : ℝ :=
  21493928854544256 * z ^ 4 - 58874055235112431 * z ^ 3 + 58891242197668104 * z ^ 2 -
    25340836685948838 * z + 3920991211707975

private def horner3 (a b c d : ℚ) : Expr Unit :=
  let z := Expr.var ()
  ((Expr.const a * z + Expr.const b) * z + Expr.const c) * z + Expr.const d

private def xExpr : Expr Unit :=
  let d : ℚ := 1185402547258787077907400
  horner3 (11288928878241896015316864 / d) (-18818212992220405132952639 / d)
    (10566517725096196208188851 / d) (-1869760945931775584883597 / d)

private def yExpr : Expr Unit :=
  let d : ℚ := 566259452048767238415171
  horner3 (5601352486213617784396416 / d) (-9386166414176963177212229 / d)
    (5275223800717868224778250 / d) (-945167634929087214791229 / d)

private noncomputable def rootX (z : ℝ) : ℝ := Expr.eval (fun _ => z) xExpr

private noncomputable def rootY (z : ℝ) : ℝ := Expr.eval (fun _ => z) yExpr

/-- Substitution certificates for the pivot equation and the two cleared
equations. Each residual is a multiple of the quartic. -/
private theorem quartic_reconstruct (z : ℝ) (hQ : witnessQuartic z = 0) :
    N1 witnessCoeff (rootY z) z = rootX z * D1 witnessCoeff (rootY z) z ∧
    F2 witnessCoeff (rootY z) z = 0 ∧ F3 witnessCoeff (rootY z) z = 0 := by
  unfold witnessQuartic at hQ
  norm_num [N1, D1, F2, F3, cleared, numeratorPoly, denominatorPoly, xFree, xLinear,
    Bilinear.eval, row, rowReactant, witnessCoeff, rootX, rootY, xExpr, yExpr, horner3]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination
      ((-429519305611602098595764093344713984 * z ^ 2 +
        259239214038794606497098922120069946 * z - 100275370879789248912895050927871425) /
        671245396867973681560645908712412607683093165400) * hQ
  · linear_combination
      ((-179823089328913626000593542451542621440 * z ^ 3 -
        144211489510550843127851632993976301542 * z ^ 2 +
        128467276911227038395594306458924114706 * z + 248300772721850811969303855399984253824) /
        320649767034570123403434401435226130107762959241) * hQ
  · linear_combination
      ((-374065307453922785710366912911335409408 * z ^ 3 +
        1338839806506910989885622220656684219630 * z ^ 2 -
        789291046716544202507838644815574686260 * z - 257865008759567232335904728583636375879) /
        320649767034570123403434401435226130107762959241) * hQ

private def zBox (k : Fin 5) : RatInterval :=
  ![⟨390275966682 / 10^12, 390275966683 / 10^12⟩,
    ⟨652417360828 / 10^12, 652417360829 / 10^12⟩,
    ⟨793382129733 / 10^12, 793382129734 / 10^12⟩,
    ⟨903026157612 / 10^12, 903026157613 / 10^12⟩,
    ⟨1, 1⟩] k

private theorem root_of_sign_change {a b : ℝ} (hab : a ≤ b)
    (h : witnessQuartic a ≤ 0 ∧ 0 ≤ witnessQuartic b ∨
      witnessQuartic b ≤ 0 ∧ 0 ≤ witnessQuartic a) :
    ∃ z, a ≤ z ∧ z ≤ b ∧ witnessQuartic z = 0 := by
  have hc : Continuous witnessQuartic := by unfold witnessQuartic; fun_prop
  rcases h with h | h
  · obtain ⟨z, hz, hr⟩ := intermediate_value_Icc hab hc.continuousOn h
    exact ⟨z, hz.1, hz.2, hr⟩
  · obtain ⟨z, hz, hr⟩ := intermediate_value_Icc' hab hc.continuousOn h
    exact ⟨z, hz.1, hz.2, hr⟩

private theorem choose_z (k : Fin 5) :
    ∃ z, (zBox k).Contains z ∧ (if k = 4 then z = 1 else witnessQuartic z = 0) := by
  fin_cases k
  · obtain ⟨z, hl, hh, hq⟩ := root_of_sign_change
      (a := (zBox 0).lo) (b := (zBox 0).hi) (by norm_num [zBox])
      (by norm_num [witnessQuartic, zBox])
    exact ⟨z, ⟨hl, hh⟩, hq⟩
  · obtain ⟨z, hl, hh, hq⟩ := root_of_sign_change
      (a := (zBox 1).lo) (b := (zBox 1).hi) (by norm_num [zBox])
      (by norm_num [witnessQuartic, zBox])
    exact ⟨z, ⟨hl, hh⟩, hq⟩
  · obtain ⟨z, hl, hh, hq⟩ := root_of_sign_change
      (a := (zBox 2).lo) (b := (zBox 2).hi) (by norm_num [zBox])
      (by norm_num [witnessQuartic, zBox])
    exact ⟨z, ⟨hl, hh⟩, hq⟩
  · obtain ⟨z, hl, hh, hq⟩ := root_of_sign_change
      (a := (zBox 3).lo) (b := (zBox 3).hi) (by norm_num [zBox])
      (by norm_num [witnessQuartic, zBox])
    exact ⟨z, ⟨hl, hh⟩, hq⟩
  · exact ⟨1, by norm_num [Contains, zBox], rfl⟩

private def coordinateExpr (k : Fin 5) (i : Species) : Expr Unit :=
  ![if k = 4 then Expr.const 1 else xExpr, if k = 4 then Expr.const 1 else yExpr, Expr.var ()] i

private noncomputable def pointAt (k : Fin 5) (z : ℝ) : State :=
  fromCoords fun i => Expr.eval (fun _ => z) (coordinateExpr k i)

private def coordinateBox (k : Fin 5) (i : Species) : RatInterval :=
  Expr.bounds (fun _ => zBox k) (coordinateExpr k i)

private theorem coordinate_enclosure (k : Fin 5) {z : ℝ} (hz : (zBox k).Contains z)
    (i : Species) : (coordinateBox k i).Contains (coord (pointAt k z) i) := by
  rw [pointAt, coord_fromCoords]
  exact Expr.bounds_sound (fun _ => z) (fun _ => zBox k) (fun _ => hz) (coordinateExpr k i)

private theorem pointAt_unit : pointAt 4 1 = unitState := by
  norm_num [pointAt, coordinateExpr, fromCoords, unitState]

private theorem pointAt_quartic {k : Fin 5} (hk : k ≠ 4) (z : ℝ) :
    pointAt k z = (rootX z, rootY z, z) := by
  simp [pointAt, coordinateExpr, fromCoords, rootX, rootY, hk]

private theorem point_positive (k : Fin 5) {z : ℝ} (hz : (zBox k).Contains z) :
    Positive (pointAt k z) := by
  apply (positive_iff_coord _).mpr
  intro i
  apply RatInterval.positive (coordinate_enclosure k hz i)
  fin_cases k <;> fin_cases i <;> decide +kernel

private def jacExpr : Matrix Species Species (Expr Species) :=
  let c : ℚ → Expr Species := Expr.const
  let x := Expr.var 0
  let y := Expr.var 1
  let z := Expr.var 2
  !![-(c 1829 + c 146 * y + c 25 * z), c 1864 + c 86 * z - c 146 * x,
        c 25 + c 86 * y - c 25 * x;
     c 3 + c 1987 * z - c 3 * y, -(c 1155 + c 3 * x + c 842 * z), c 7 + c 1987 * x - c 842 * y;
     c 2 + c 273 * y - c 2 * z, c 1722 + c 273 * x - c 1916 * z, -(c 81 + c 2 * x + c 1916 * y)]

private theorem witness_J21 (u : State) :
    J21 witnessCoeff u = fun i j => Expr.eval (coord u) (jacExpr i j) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [J21, Fin.sum_univ_succ, signed, consumes, present, reactantComplex, dMonomial,
      witnessCoeff, jacExpr, coord] <;> ring

private def a1Expr : Expr Species := -(jacExpr 0 0 + jacExpr 1 1 + jacExpr 2 2)

private def a2Expr : Expr Species := principalMinors₂ jacExpr

private def detExpr : Expr Species :=
  jacExpr 0 0 * jacExpr 1 1 * jacExpr 2 2 - jacExpr 0 0 * jacExpr 1 2 * jacExpr 2 1
    - jacExpr 0 1 * jacExpr 1 0 * jacExpr 2 2 + jacExpr 0 1 * jacExpr 1 2 * jacExpr 2 0
    + jacExpr 0 2 * jacExpr 1 0 * jacExpr 2 1 - jacExpr 0 2 * jacExpr 1 1 * jacExpr 2 0

/-- The determinant of the two cleared equations, in the column order y,z. -/
private def detClearedExpr : Expr Species :=
  let c : ℚ → Expr Species := Expr.const
  let y := Expr.var 1
  let z := Expr.var 2
  let f₂y := -c 246380 * y * z - c 348444 * y + c 149832 * z * z +
    c 2136080 * z - c 2106540
  let f₂z := -c 123190 * y * y + c 299664 * y * z + c 2136080 * y + c 99700 * z + c 62628
  let f₃y := -c 512516 * y * z + c 1520568 * y - c 48072 * z * z -
    c 3469871 * z + c 3160383
  let f₃z := -c 256258 * y * y - c 96144 * y * z - c 3469871 * y - c 4150 * z - c 148099
  f₂y * f₃z - f₂z * f₃y

private def marginExpr : Expr Species := a1Expr * a2Expr + detExpr

private theorem eval_a1Expr (u : State) :
    Expr.eval (coord u) a1Expr = rhA1 (J21 witnessCoeff u) := by
  simp [a1Expr, witness_J21, rhA1, Matrix.trace, Matrix.diag, Fin.sum_univ_succ, add_assoc]

private theorem eval_a2Expr (u : State) :
    Expr.eval (coord u) a2Expr = rhA2 (J21 witnessCoeff u) := by
  simp [a2Expr, witness_J21, rhA2, principalMinors₂]

private theorem eval_detExpr (u : State) :
    Expr.eval (coord u) detExpr = detJ21 witnessCoeff u := by
  rw [detJ21, Matrix.det_fin_three, witness_J21]
  simp [detExpr]

private theorem eval_detClearedExpr (u : State) :
    Expr.eval (coord u) detClearedExpr = detJ_F witnessCoeff u.2.1 u.2.2 := by
  rw [detJ_F, Matrix.det_fin_two]
  norm_num [detClearedExpr, coord, J_F, D1, N1, denominatorPoly, numeratorPoly, xFree, xLinear,
    Bilinear.eval, Bilinear.partial, row, rowReactant, witnessCoeff]
  ring

private theorem eval_marginExpr (u : State) :
    Expr.eval (coord u) marginExpr =
      rhA1 (J21 witnessCoeff u) * rhA2 (J21 witnessCoeff u) + detJ21 witnessCoeff u := by
  simp only [marginExpr, Expr.eval_add, Expr.eval_mul, eval_a1Expr, eval_a2Expr, eval_detExpr]

private theorem witness_eval_enclosure (k : Fin 5) {z : ℝ} (hz : (zBox k).Contains z)
    (e : Expr Species) :
    (Expr.bounds (coordinateBox k) e).Contains (Expr.eval (coord (pointAt k z)) e) :=
  Expr.bounds_sound _ _ (coordinate_enclosure k hz) e

set_option maxRecDepth 4096 in
private theorem interval_certs (k : Fin 5) :
    if k.val % 2 = 0 then
      0 < (Expr.bounds (coordinateBox k) detClearedExpr).lo ∧
        0 < (Expr.bounds (coordinateBox k) a1Expr).lo ∧
        0 < (Expr.bounds (coordinateBox k) a2Expr).lo ∧
        0 < (Expr.bounds (coordinateBox k) marginExpr).lo
    else (Expr.bounds (coordinateBox k) detClearedExpr).hi < 0 := by
  fin_cases k <;> decide +kernel

private theorem witness_sums :
    0 < positiveSum witnessCoeff unitState 0 ∧ 0 < negativeSum witnessCoeff unitState 0 := by
  norm_num [positiveSum, negativeSum, groupSum, Fin.sum_univ_succ, unitState, monomial,
    consumes, present, reactantComplex, witnessCoeff]

private theorem witness_N1_D1_pos {y z : ℝ} (hy : 0 < y) (hz : 0 < z) :
    0 < N1 witnessCoeff y z ∧ 0 < D1 witnessCoeff y z :=
  positive_N1_D1 witnessCoeff witness_sums.1 witness_sums.2 hy hz

private theorem point_steady (k : Fin 5) {z : ℝ} (hz : (zBox k).Contains z)
    (hq : if k = 4 then z = 1 else witnessQuartic z = 0) :
    IsPosSS21 witnessCoeff (pointAt k z) := by
  have hp := point_positive k hz
  by_cases hk : k = 4
  · subst k
    have h : z = 1 := hq
    subst z
    refine ⟨hp, ?_⟩
    rw [pointAt_unit, unitState, witness_f21]
    norm_num
  · have hQ : witnessQuartic z = 0 := by simpa [hk] using hq
    rw [pointAt_quartic hk] at hp ⊢
    obtain ⟨hX, h2, h3⟩ := quartic_reconstruct z hQ
    have hD := (witness_N1_D1_pos hp.2.1 hp.2.2).2
    have hx : rootX z = solveX witnessCoeff (rootY z) z := (eq_div_iff hD.ne').mpr hX.symm
    obtain ⟨e, _, hInv⟩ := global_x_elimination_of_sums witnessCoeff witness_sums.1 witness_sums.2
    let v : {v // IsPositiveZero witnessCoeff v} := ⟨(rootY z, z), hp.2.1, hp.2.2, h2, h3⟩
    have hv := (e.symm v).property
    rw [hInv] at hv
    change IsPosSS21 witnessCoeff (solveX witnessCoeff (rootY z) z, rootY z, z) at hv
    exact hx ▸ hv

private theorem point_signs (k : Fin 5) {z : ℝ} (hz : (zBox k).Contains z)
    (hs : IsPosSS21 witnessCoeff (pointAt k z)) :
    (if k.val % 2 = 0 then detJ21 witnessCoeff (pointAt k z) < 0
      else 0 < detJ21 witnessCoeff (pointAt k z)) ∧
    (k.val % 2 = 0 → RouthHurwitzStable (J21 witnessCoeff (pointAt k z))) := by
  obtain ⟨x, y, t, hu⟩ : ∃ x y t, pointAt k z = (x, y, t) := ⟨_, _, _, rfl⟩
  rw [hu] at hs ⊢
  obtain ⟨hy, ht⟩ := hs.1.2
  obtain ⟨hN, hD⟩ := witness_N1_D1_pos hy ht
  obtain ⟨hx, h2, h3⟩ := (x_elimination_iff witnessCoeff hy ht hN hD).mp hs
  have hSchur := schur_jacobian witnessCoeff x y t hD.ne' hx h2 h3
  have hd := witness_eval_enclosure k hz detClearedExpr
  rw [eval_detClearedExpr, hu] at hd
  have cert := interval_certs k
  by_cases hk : k.val % 2 = 0
  · simp only [hk, ↓reduceIte] at cert ⊢
    have hn : detJ21 witnessCoeff (x, y, t) < 0 := by
      rw [hSchur]
      exact div_neg_of_neg_of_pos (neg_neg_of_pos (RatInterval.positive hd cert.1)) hD
    refine ⟨hn, fun _ => ⟨?_, ?_, neg_pos.mpr hn, ?_⟩⟩
    · simpa only [eval_a1Expr, hu] using
        RatInterval.positive (witness_eval_enclosure k hz a1Expr) cert.2.1
    · simpa only [eval_a2Expr, hu] using
        RatInterval.positive (witness_eval_enclosure k hz a2Expr) cert.2.2.1
    · have hm := RatInterval.positive (witness_eval_enclosure k hz marginExpr) cert.2.2.2
      rw [eval_marginExpr, hu] at hm
      change -detJ21 witnessCoeff (x, y, t) < _
      linarith only [hm]
  · simp only [hk, ↓reduceIte, false_implies, and_true] at cert ⊢
    rw [hSchur]
    exact div_pos (neg_pos.mpr (RatInterval.negative hd cert)) hD

private theorem zBox_ordered (i j : Fin 5) (h : i < j) : (zBox i).hi < (zBox j).lo := by
  revert i j
  decide +kernel

/-- The integer-rate basis lift, with zeros off the basis. -/
noncomputable def witnessRates : StdReaction → ℝ := ratesOfCoeff witnessCoeff

theorem witnessRates_nat (e : StdReaction) : ∃ n : ℕ, witnessRates e = n := by
  by_cases he : e ∈ Set.range basisReaction
  · obtain ⟨⟨i, r⟩, rfl⟩ := he
    rw [witnessRates, ratesOfCoeff_basisReaction]
    fin_cases i <;> fin_cases r <;> exact ⟨_, rfl⟩
  · exact ⟨0, by simpa only [witnessRates, Nat.cast_zero] using
        ratesOfCoeff_support witnessCoeff e he⟩

theorem witnessRates_bimolecular :
    ∃ e : StdReaction, molecularity (reactantComplex e.val.1) = 2 ∧ 0 < witnessRates e := by
  refine ⟨basisReaction (1, 5), by decide, ?_⟩
  rw [witnessRates, ratesOfCoeff_basisReaction]
  norm_num [witnessCoeff]

theorem witnessRates_inflows (i : Species) :
    ∃ e : StdReaction, 0 < witnessRates e ∧ ∀ j, net e j = if j = i then 1 else 0 := by
  refine ⟨basisReaction (i, 0), ?_, ?_⟩
  · rw [witnessRates, ratesOfCoeff_basisReaction]
    fin_cases i <;> norm_num [witnessCoeff]
  · intro j
    fin_cases i <;> fin_cases j <;>
      norm_num [basisReaction, flipProduct, net, stoich, present, reactantComplex]

/-- Five distinct positive equilibria of an integer-rate, quadratic network.
The order is by increasing z, and all Jacobians are for the original ODE. -/
theorem exists_five_nondeg_pos_ss_tristable :
    ∃ κ : StdReaction → ℝ, (∀ e, 0 ≤ κ e) ∧ (∀ e, ∃ n : ℕ, κ e = n) ∧
      (∃ e, molecularity (reactantComplex e.val.1) = 2 ∧ 0 < κ e) ∧
      (∀ i, ∃ e, 0 < κ e ∧ ∀ j, net e j = if j = i then 1 else 0) ∧
      ∃ u : Fin 5 → State, Function.Injective u ∧ StrictMono (fun k => (u k).2.2) ∧
        u 4 = unitState ∧
        (∀ k, IsNondegeneratePosSS κ (u k)) ∧
        (∀ k, k.val % 2 = 0 → RouthHurwitzStable (J_f κ (u k))) ∧
        (∀ k, if k.val % 2 = 0 then detJ_f κ (u k) < 0 else 0 < detJ_f κ (u k)) := by
  classical
  choose z hz hQ using choose_z
  let u (k : Fin 5) := pointAt k (z k)
  have ho : StrictMono (fun k => (u k).2.2) := by
    intro i j hij
    change z i < z j
    exact (hz i).2.trans_lt ((Rat.cast_lt.mpr (zBox_ordered i j hij)).trans_le (hz j).1)
  have hunit : u 4 = unitState := by
    have hz4 : z 4 = 1 := hQ 4
    exact (congrArg (pointAt 4) hz4).trans pointAt_unit
  have steady (k : Fin 5) := point_steady k (hz k) (hQ k)
  have signs (k : Fin 5) := point_signs k (hz k) (steady k)
  have hκ := ratesOfCoeff_agrees witnessCoeff
  have hf : f witnessRates = f21 witnessCoeff := hκ.1
  have hJ : J_f witnessRates = J21 witnessCoeff := hκ.2
  have hdet (v : State) : detJ_f witnessRates v = detJ21 witnessCoeff v :=
    congrArg Matrix.det (congrFun hJ v)
  refine ⟨witnessRates, ratesOfCoeff_nonneg witnessCoeff, witnessRates_nat,
    witnessRates_bimolecular, witnessRates_inflows, u, ?_, ho, hunit, ?_, ?_, ?_⟩
  · intro i j hij
    exact ho.injective (congrArg (fun v : State => v.2.2) hij)
  · intro k
    obtain ⟨hp, hs⟩ := steady k
    refine ⟨hp, by rw [hf]; exact hs, ?_⟩
    rw [hdet]
    by_cases hk : k.val % 2 = 0
    · exact (show detJ21 witnessCoeff (u k) < 0 from by simpa [hk] using (signs k).1).ne
    · exact (show 0 < detJ21 witnessCoeff (u k) from by simpa [hk] using (signs k).1).ne'
  · intro k hk
    rw [hJ]
    exact (signs k).2 hk
  · intro k
    rw [hdet]
    exact (signs k).1

end ZeroOneCRNT
