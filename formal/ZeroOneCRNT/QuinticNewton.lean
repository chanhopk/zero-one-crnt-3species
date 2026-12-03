module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.Algebra.BigOperators.Ring.Multiset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# The four scaled Newton inequalities for five real roots

The scaling is the binomial-coefficient scaling in manuscript §5.3 and
`newton_polynomials` in `search/algebraic/m7_s7_close46.py`. The first
two identities are sums of pair squares and matching squares. The other
two use the corresponding complementary products, without division or
a nonvanishing assumption on the roots.
-/

@[expose] public section

namespace ZeroOneCRNT.QuinticNewton

open scoped BigOperators

def roots (x : Fin 5 → ℝ) : Multiset ℝ :=
  x 0 ::ₘ x 1 ::ₘ x 2 ::ₘ x 3 ::ₘ x 4 ::ₘ 0

theorem roots_eq_map_univ (x : Fin 5 → ℝ) :
    roots x = (Finset.univ : Finset (Fin 5)).val.map x := by
  calc
    roots x = (List.ofFn x : Multiset ℝ) := rfl
    _ = _ := (Fin.univ_val_map x).symm

/-- The Newton difference for eₖ / choose(5,k), with positive binomial
denominators cleared. -/
noncomputable def scaledNewton (s : Multiset ℝ) (k : ℕ) : ℝ :=
  (Nat.choose 5 (k - 1) : ℝ) * (Nat.choose 5 (k + 1) : ℝ) * s.esymm k ^ 2 -
    (Nat.choose 5 k : ℝ) ^ 2 * s.esymm (k - 1) * s.esymm (k + 1)

private theorem esymm_cons_succ (a : ℝ) (s : Multiset ℝ) (k : ℕ) :
    (a ::ₘ s).esymm (k + 1) = s.esymm (k + 1) + a * s.esymm k := by
  rw [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_add, Multiset.sum_add,
    Multiset.map_map]
  simp only [Multiset.esymm, Function.comp_apply, Multiset.prod_cons, Multiset.sum_map_mul_left]

private theorem esymm_zero_succ (k : ℕ) : (0 : Multiset ℝ).esymm (k + 1) = 0 := by
  simp [Multiset.esymm, Multiset.powersetCard_zero_right]

private theorem esymm_singleton_ge_two (x : ℝ) (k : ℕ) :
    ({x} : Multiset ℝ).esymm (k + 2) = 0 := by
  apply Multiset.esymm_of_card_lt
  rw [Multiset.card_singleton]
  omega

noncomputable def pairSquares (x : Fin 5 → ℝ) : ℝ :=
  ∑ i, ∑ j, if i < j then (x i - x j) ^ 2 else 0

private theorem pairSquares_nonneg (x : Fin 5 → ℝ) : 0 ≤ pairSquares x := by
  unfold pairSquares
  refine Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => ?_))
  split
  · exact sq_nonneg _
  · exact le_rfl

def matchingSquares (a b c d : ℝ) : ℝ :=
  (a * b - c * d) ^ 2 + (a * c - b * d) ^ 2 + (a * d - b * c) ^ 2

/-- At index i, use the four numbers obtained by omitting index i. -/
def quadrupleSquares (x : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![matchingSquares (x 1) (x 2) (x 3) (x 4),
    matchingSquares (x 0) (x 2) (x 3) (x 4),
    matchingSquares (x 0) (x 1) (x 3) (x 4),
    matchingSquares (x 0) (x 1) (x 2) (x 4),
    matchingSquares (x 0) (x 1) (x 2) (x 3)]

private theorem quadrupleSquares_nonneg (x : Fin 5 → ℝ) (i : Fin 5) :
    0 ≤ quadrupleSquares x i := by
  have h (a b c d : ℝ) : 0 ≤ matchingSquares a b c d := by
    unfold matchingSquares
    positivity
  fin_cases i <;> exact h _ _ _ _

/-- At index i, take the product of the other four numbers. -/
def complementProducts (x : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![x 1 * x 2 * x 3 * x 4, x 0 * x 2 * x 3 * x 4, x 0 * x 1 * x 3 * x 4,
    x 0 * x 1 * x 2 * x 4, x 0 * x 1 * x 2 * x 3]

theorem scaledNewton_one_sos (x : Fin 5 → ℝ) :
    scaledNewton (roots x) 1 = (5 / 2) * pairSquares x := by
  norm_num [scaledNewton, Nat.choose, roots, esymm_cons_succ, esymm_zero_succ, pairSquares,
    Fin.sum_univ_succ]
  ring

theorem esymm_two_sos (x : Fin 5 → ℝ) :
    3 * ((roots x).esymm 2 ^ 2 - 2 * (roots x).esymm 1 * (roots x).esymm 3) =
      ∑ i, quadrupleSquares x i := by
  norm_num [roots, esymm_cons_succ, esymm_zero_succ, Fin.sum_univ_succ,
    esymm_singleton_ge_two, quadrupleSquares, matchingSquares]
  ring

theorem esymm_three_sos (x : Fin 5 → ℝ) :
    3 * ((roots x).esymm 3 ^ 2 - 2 * (roots x).esymm 2 * (roots x).esymm 4) =
      ∑ i, (x i) ^ 2 * quadrupleSquares x i := by
  norm_num [roots, esymm_cons_succ, esymm_zero_succ, Fin.sum_univ_succ,
    esymm_singleton_ge_two, quadrupleSquares, matchingSquares]
  ring

theorem scaledNewton_four_sos (x : Fin 5 → ℝ) :
    scaledNewton (roots x) 4 = (5 / 2) * pairSquares (complementProducts x) := by
  norm_num [scaledNewton, Nat.choose, roots, esymm_cons_succ, esymm_zero_succ, pairSquares,
    esymm_singleton_ge_two, complementProducts, Fin.sum_univ_succ]
  ring

/-- The four scaled inequalities, indexed by the degree of the elementary
symmetric function. Repeated and zero real roots are allowed. -/
theorem scaledNewton_nonneg (x : Fin 5 → ℝ) {k : ℕ} (hk : 0 < k) (hk5 : k < 5) :
    0 ≤ scaledNewton (roots x) k := by
  have hk' : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hk' with rfl | rfl | rfl | rfl
  · rw [scaledNewton_one_sos]
    exact mul_nonneg (by norm_num) (pairSquares_nonneg x)
  · have h : 0 ≤ ∑ i, quadrupleSquares x i :=
      Finset.sum_nonneg (fun i _ => quadrupleSquares_nonneg x i)
    rw [← esymm_two_sos] at h
    norm_num [scaledNewton, Nat.choose]
    nlinarith only [h]
  · have h : 0 ≤ ∑ i, (x i) ^ 2 * quadrupleSquares x i :=
      Finset.sum_nonneg (fun i _ => mul_nonneg (sq_nonneg _) (quadrupleSquares_nonneg x i))
    rw [← esymm_three_sos] at h
    norm_num [scaledNewton, Nat.choose]
    nlinarith only [h]
  · rw [scaledNewton_four_sos]
    exact mul_nonneg (by norm_num) (pairSquares_nonneg (complementProducts x))

/-- Use with a polynomial's multiset of five real roots, counted with
multiplicity. The expression is in terms of Mathlib's `Multiset.esymm`. -/
theorem multiset_scaledNewton_nonneg {s : Multiset ℝ} (hcard : s.card = 5)
    {k : ℕ} (hk : 0 < k) (hk5 : k < 5) : 0 ≤ scaledNewton s k := by
  obtain ⟨a, s₄, rfl, h₄⟩ := Multiset.card_eq_succ_iff.mp hcard
  obtain ⟨b, s₃, rfl, h₃⟩ := Multiset.card_eq_succ_iff.mp h₄
  obtain ⟨c, s₂, rfl, h₂⟩ := Multiset.card_eq_succ_iff.mp h₃
  obtain ⟨d, s₁, rfl, h₁⟩ := Multiset.card_eq_succ_iff.mp h₂
  obtain ⟨e, s₀, rfl, h₀⟩ := Multiset.card_eq_succ_iff.mp h₁
  rw [Multiset.card_eq_zero.mp h₀]
  exact scaledNewton_nonneg ![a, b, c, d, e] hk hk5

end ZeroOneCRNT.QuinticNewton
