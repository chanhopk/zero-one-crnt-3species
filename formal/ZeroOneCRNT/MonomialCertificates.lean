module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Exact rational monomial certificates

The rows follow the archive format in `EXCLUSION_GUIDE.md`: each row names a
strict or weak test, gives a vector of natural exponents, and supplies a rational
weight. The checker groups contributions at equal exponents over `ℚ`. Soundness
uses the signs of the named tests at strictly positive real parameters.
-/

@[expose] public section

namespace ZeroOneCRNT.MonomialCertificates

open scoped BigOperators

abbrev Exponents (n : ℕ) := Fin n → ℕ

/-- A sparse term list. Repeated exponents are allowed and their coefficients add. -/
abbrev SparsePolynomial (n : ℕ) := List (Exponents n × ℚ)

def coefficient {n : ℕ} (poly : SparsePolynomial n) (d : Exponents n) : ℚ :=
  (poly.map fun term : Exponents n × ℚ => if term.1 = d then term.2 else 0).sum

noncomputable def monomialValue {n : ℕ} (x : Fin n → ℝ) (d : Exponents n) : ℝ :=
  ∏ i, x i ^ d i

noncomputable def eval {n : ℕ} (x : Fin n → ℝ) (poly : SparsePolynomial n) : ℝ :=
  (poly.map fun term => (term.2 : ℝ) * monomialValue x term.1).sum

structure SignTest (n : ℕ) where
  polynomial : SparsePolynomial n
  strict : Bool

def SignTest.Holds {n : ℕ} (test : SignTest n) (x : Fin n → ℝ) : Prop :=
  if test.strict then 0 < eval x test.polynomial else 0 ≤ eval x test.polynomial

structure Summand (n : ℕ) (Name : Type*) where
  name : Name
  shift : Exponents n
  weight : ℚ

def shiftedTerms {n : ℕ} (weight : ℚ) (shift : Exponents n)
    (poly : SparsePolynomial n) : SparsePolynomial n :=
  poly.map fun term => ((fun i => shift i + term.1 i), weight * term.2)

def combinedTerms {n : ℕ} {Name : Type*} (tests : Name → SignTest n)
    (rows : List (Summand n Name)) : SparsePolynomial n :=
  rows.flatMap fun row => shiftedTerms row.weight row.shift (tests row.name).polynomial

/-- Check every occurring exponent of the combined sum. A zero-weight row cannot
supply the required strict inequality. -/
def check {n : ℕ} {Name : Type*} (tests : Name → SignTest n)
    (rows : List (Summand n Name)) : Bool :=
  let total := combinedTerms tests rows
  rows.all (fun row => decide (0 ≤ row.weight)) &&
    (total.all (fun term => decide (coefficient total term.1 ≤ 0)) &&
      (rows.any (fun row => decide (0 < row.weight) && (tests row.name).strict) ||
        total.any (fun term => decide (coefficient total term.1 < 0))))

private theorem coefficient_eq_zero_of_absent {n : ℕ} (poly : SparsePolynomial n)
    (d : Exponents n) (h : ∀ term ∈ poly, term.1 ≠ d) : coefficient poly d = 0 := by
  induction poly with
  | nil => rfl
  | cons term rest ih =>
    have hrest := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    have hterm := h term (by simp)
    change (if term.1 = d then term.2 else 0) + coefficient rest d = 0
    rw [ite_eq_right hterm, hrest, add_zero]

private noncomputable def toMvPolynomial {n : ℕ} :
    SparsePolynomial n → MvPolynomial (Fin n) ℚ
  | [] => 0
  | (d, c) :: rest =>
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm d) c + toMvPolynomial rest

private theorem coeff_toMvPolynomial {n : ℕ} (poly : SparsePolynomial n) (d : Fin n →₀ ℕ) :
    (toMvPolynomial poly).coeff d = coefficient poly d := by
  induction poly with
  | nil => simp [toMvPolynomial, coefficient]
  | cons term rest ih =>
    obtain ⟨e, c⟩ := term
    have he : Finsupp.equivFunOnFinite.symm e = d ↔ e = (d : Exponents n) :=
      Finsupp.equivFunOnFinite.symm_apply_eq
    simpa only [toMvPolynomial, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      MvPolynomial.coeff_monomial, he, coefficient, List.map_cons, List.sum_cons, Prod.fst,
      Prod.snd] using
      congrArg (fun q => (if e = (d : Exponents n) then c else 0) + q) ih

private theorem eval_toMvPolynomial {n : ℕ} (x : Fin n → ℝ) (poly : SparsePolynomial n) :
    (toMvPolynomial poly).eval₂ (Rat.castHom ℝ) x = eval x poly := by
  induction poly with
  | nil => simp [toMvPolynomial, eval]
  | cons term rest ih =>
    obtain ⟨d, c⟩ := term
    simp only [toMvPolynomial, MvPolynomial.eval₂_add, MvPolynomial.eval₂_monomial,
      Finsupp.prod_pow, Finsupp.coe_equivFunOnFinite_symm, Rat.coe_castHom, ih]
    rfl

private theorem monomialValue_pos {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 < x i)
    (d : Exponents n) : 0 < monomialValue x d :=
  Finset.prod_pos fun i _ => pow_pos (hx i) (d i)

private theorem eval_nonpos {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 < x i)
    {poly : SparsePolynomial n} (h : ∀ d, coefficient poly d ≤ 0) : eval x poly ≤ 0 := by
  rw [← eval_toMvPolynomial, MvPolynomial.eval₂_eq']
  apply Finset.sum_nonpos
  intro d _
  exact mul_nonpos_of_nonpos_of_nonneg
    (Rat.cast_nonpos.mpr (by rw [coeff_toMvPolynomial]; exact h d)) (monomialValue_pos hx d).le

private theorem eval_neg {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 < x i)
    {poly : SparsePolynomial n} (h : ∀ d, coefficient poly d ≤ 0)
    {d : Exponents n} (hd : coefficient poly d < 0) : eval x poly < 0 := by
  let e := Finsupp.equivFunOnFinite.symm d
  have he : (toMvPolynomial poly).coeff e < 0 := by
    simpa only [coeff_toMvPolynomial, e, Finsupp.coe_equivFunOnFinite_symm] using hd
  rw [← eval_toMvPolynomial, MvPolynomial.eval₂_eq']
  have hle (b : Fin n →₀ ℕ) :
      ((toMvPolynomial poly).coeff b : ℝ) * monomialValue x b ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (Rat.cast_nonpos.mpr (by rw [coeff_toMvPolynomial]; exact h b))
      (monomialValue_pos hx b).le
  have hlt : ((toMvPolynomial poly).coeff e : ℝ) * monomialValue x e < 0 :=
    mul_neg_of_neg_of_pos (Rat.cast_lt_zero.mpr he) (monomialValue_pos hx e)
  simpa only [Finset.sum_const_zero, monomialValue, Rat.coe_castHom] using
    (Finset.sum_lt_sum (s := (toMvPolynomial poly).support) (g := fun _ => (0 : ℝ))
      (fun b _ => hle b) ⟨e, MvPolynomial.mem_support_iff.mpr he.ne, hlt⟩)

private theorem monomialValue_add {n : ℕ} (x : Fin n → ℝ) (d e : Exponents n) :
    monomialValue x (fun i => d i + e i) = monomialValue x d * monomialValue x e := by
  simp only [monomialValue, pow_add, Finset.prod_mul_distrib]

private theorem eval_shiftedTerms {n : ℕ} (x : Fin n → ℝ) (w : ℚ) (d : Exponents n)
    (poly : SparsePolynomial n) :
    eval x (shiftedTerms w d poly) = (w : ℝ) * monomialValue x d * eval x poly := by
  induction poly with
  | nil => simp [eval, shiftedTerms]
  | cons term rest ih =>
    obtain ⟨e, c⟩ := term
    change ((w * c : ℚ) : ℝ) * monomialValue x (fun i => d i + e i) +
      eval x (shiftedTerms w d rest) =
        (w : ℝ) * monomialValue x d * ((c : ℝ) * monomialValue x e + eval x rest)
    rw [ih, Rat.cast_mul, monomialValue_add]
    ring

private theorem eval_combinedTerms {n : ℕ} {Name : Type*} (x : Fin n → ℝ)
    (tests : Name → SignTest n) (rows : List (Summand n Name)) :
    eval x (combinedTerms tests rows) =
      (rows.map fun row =>
        (row.weight : ℝ) * monomialValue x row.shift * eval x (tests row.name).polynomial).sum := by
  have eval_append (a b : SparsePolynomial n) : eval x (a ++ b) = eval x a + eval x b := by
    simp only [eval, List.map_append, List.sum_append]
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    change eval x (shiftedTerms row.weight row.shift (tests row.name).polynomial ++
      combinedTerms tests rest) = _
    rw [eval_append, eval_shiftedTerms, ih]
    rfl

/-- Acceptance rules out simultaneous satisfaction of the tests used by the rows,
at any strictly positive real parameter vector. -/
theorem check_sound {n : ℕ} {Name : Type*} {tests : Name → SignTest n}
    {rows : List (Summand n Name)} (hcheck : check tests rows = true)
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) :
    ¬ (∀ row ∈ rows, (tests row.name).Holds x) := by
  intro htests
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq] at hcheck
  obtain ⟨hw, hc, hstrict⟩ := hcheck
  let total := combinedTerms tests rows
  have hcoeff (d : Exponents n) : coefficient total d ≤ 0 := by
    by_cases h : ∃ term ∈ total, term.1 = d
    · obtain ⟨term, hmem, rfl⟩ := h
      exact hc term hmem
    · have hz := coefficient_eq_zero_of_absent total d (fun term hm he => h ⟨term, hm, he⟩)
      rw [hz]
  let value (row : Summand n Name) :=
    (row.weight : ℝ) * monomialValue x row.shift * eval x (tests row.name).polynomial
  have hval (row : Summand n Name) (hr : row ∈ rows) : 0 ≤ value row := by
    have ht : 0 ≤ eval x (tests row.name).polynomial := by
      have hs := htests row hr
      unfold SignTest.Holds at hs
      split at hs
      · exact hs.le
      · exact hs
    exact mul_nonneg (mul_nonneg (Rat.cast_nonneg.mpr (hw row hr))
      (monomialValue_pos hx _).le) ht
  have hmem (y : ℝ) (hy : y ∈ rows.map value) : 0 ≤ y := by
    obtain ⟨row, hr, rfl⟩ := List.mem_map.mp hy
    exact hval row hr
  have heval : eval x total = (rows.map value).sum := eval_combinedTerms x tests rows
  rcases hstrict with ⟨row, hr, hweight, htest⟩ | ⟨term, _, hnegative⟩
  · have ht : 0 < eval x (tests row.name).polynomial := by
      simpa only [SignTest.Holds, htest, ite_true] using htests row hr
    have hpositive : 0 < value row :=
      mul_pos (mul_pos (Rat.cast_pos.mpr hweight) (monomialValue_pos hx _)) ht
    have hsum : 0 < (rows.map value).sum :=
      hpositive.trans_le (List.single_le_sum hmem _ (List.mem_map.mpr ⟨row, hr, rfl⟩))
    exact (not_lt_of_ge (eval_nonpos hx hcoeff)) (heval.symm ▸ hsum)
  · have hsum : 0 ≤ eval x total := heval.symm ▸ List.sum_nonneg hmem
    exact (not_lt_of_ge hsum) (eval_neg hx hcoeff hnegative)

/-! The three primitive degree-three tests and the three rows archived for orbit 7774721. -/

/-- Names 0, 1, and 2 stand for the archive keys `0:coefficient_3`,
`1:coefficient_3`, and `2:coefficient_3`. -/
def orbit7774721Test (axis : Fin 3) : SignTest 3 :=
  let primitive : SparsePolynomial 3 :=
    [(![2, 1, 0], -4), (![2, 0, 0], 1), (![1, 2, 0], -4), (![1, 1, 1], -8),
      (![1, 1, 0], -8), (![1, 0, 1], -1), (![0, 2, 0], 1), (![0, 1, 1], -1)]
  let permutation : Fin 3 → Fin 3 := ![![0, 1, 2], ![0, 2, 1], ![2, 0, 1]] axis
  ⟨primitive.map (fun term => (term.1 ∘ permutation, term.2)), true⟩

def orbit7774721Rows : List (Summand 3 (Fin 3)) :=
  [⟨0, ![0, 0, 1], 1⟩, ⟨1, ![0, 1, 0], 1⟩, ⟨2, ![1, 0, 0], 1⟩]

/-- Primitive coefficient test with incident rates `a,b` and opposite rate `c`.
Multiplication by `2*c` recovers the undivided coefficient. -/
def orbit7774721PrimitiveValue (a b c : ℝ) : ℝ :=
  -(4 * a ^ 2 * b - a ^ 2 + 4 * a * b ^ 2 + 8 * a * b * c +
    8 * a * b + a * c - b ^ 2 + b * c)

theorem orbit7774721_eval_test (axis : Fin 3) (x : Fin 3 → ℝ) :
    eval x (orbit7774721Test axis).polynomial =
      ![orbit7774721PrimitiveValue (x 0) (x 1) (x 2),
        orbit7774721PrimitiveValue (x 0) (x 2) (x 1),
        orbit7774721PrimitiveValue (x 1) (x 2) (x 0)] axis := by
  fin_cases axis <;>
    norm_num [eval, orbit7774721Test, List.sum_cons, monomialValue, Fin.prod_univ_succ,
      Function.comp_apply, orbit7774721PrimitiveValue] <;> ring

set_option maxRecDepth 4096 in
theorem orbit7774721_check : check orbit7774721Test orbit7774721Rows = true := by
  decide +kernel

theorem orbit7774721_primitive_certificate {x : Fin 3 → ℝ} (hx : ∀ i, 0 < x i) :
    ¬ (∀ axis, 0 < eval x (orbit7774721Test axis).polynomial) := by
  intro h
  apply check_sound orbit7774721_check hx
  intro row _
  simpa only [SignTest.Holds, orbit7774721Test, ite_true] using h row.name

end ZeroOneCRNT.MonomialCertificates
