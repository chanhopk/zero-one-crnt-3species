module

public import ZeroOneCRNT.Reduction
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option linter.style.header false

/-! Classical inputs shared by the degree arguments in manuscript Sections 6 and 7. -/

@[expose] public section

namespace ZeroOneCRNT.LowMixed

open scoped BigOperators

abbrev Vec := Species → ℝ

noncomputable def jac (F : Vec → Vec) (u : Vec) : Matrix Species Species ℝ :=
  fun i j => fderiv ℝ F u (Pi.single j 1) i

noncomputable def detAt (F : Vec → Vec) (u : Vec) : ℝ :=
  (jac F u).det

noncomputable def index (F : Vec → Vec) (u : Vec) : ℤ := if detAt F u < 0 then -1 else 1

/-- Brouwer degree at target zero. The fields are restricted to bounded open sets in
three dimensions; extensions off the closure play no role. -/
structure DegreeFacts where
  /-- Deimling, *Nonlinear Functional Analysis*, Definition 2.3.
  Only admissible arguments enter the properties below. -/
  degree : (Vec → Vec) → Set Vec → ℤ
  /-- Deimling, *Nonlinear Functional Analysis*, Theorem 3.1 (d3).
  The product map supplies the homotopy and the target is fixed at zero. -/
  homotopy : ∀ (U : Set Vec) (H : ℝ × Vec → Vec),
    IsOpen U → IsCompact (closure U) → Continuous H →
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ frontier U, H (t, u) ≠ 0) →
    degree (fun u => H (0, u)) U = degree (fun u => H (1, u)) U
  /-- Deimling, *Nonlinear Functional Analysis*, Definition 2.1.
  At a regular value, sum the determinant signs over the complete regular zero set. -/
  regular_sum : ∀ (U : Set Vec) (F : Vec → Vec) (roots : Finset Vec),
    IsOpen U → IsCompact (closure U) → ContDiff ℝ 1 F →
    (∀ u ∈ frontier U, F u ≠ 0) →
    (∀ u, u ∈ roots ↔ u ∈ U ∧ F u = 0) →
    (∀ u ∈ roots, detAt F u ≠ 0) →
    degree F U = ∑ u ∈ roots, index F u

  /-- Deimling, *Nonlinear Functional Analysis*, Theorem 3.1 (d2).
  Additivity for two disjoint open subsets containing all zeros in the closure. -/
  additivity : ∀ (U U₁ U₂ : Set Vec) (F : Vec → Vec),
    IsOpen U → IsCompact (closure U) → Continuous F →
    IsOpen U₁ → IsOpen U₂ → Disjoint U₁ U₂ → U₁ ⊆ U → U₂ ⊆ U →
    (∀ u ∈ closure U, F u = 0 → u ∈ U₁ ∪ U₂) →
    degree F U = degree F U₁ + degree F U₂

/-- Salamon, *Differential Topology*, Theorem 1.2.1 (Sard).
The interface restricts the smooth theorem to real-analytic maps with target `ℝ³`.
The low-mixed argument applies it to polynomial maps and their compositions
with coordinate projections. -/
def SardFacts : Prop :=
  ∀ (n : ℕ) (U : Set (Fin n → ℝ)) (F : (Fin n → ℝ) → Vec),
    IsOpen U → ContDiffOn ℝ ⊤ F U →
      MeasureTheory.volume (F '' {u ∈ U | ¬ Function.Surjective (fderiv ℝ F u)}) = 0

end ZeroOneCRNT.LowMixed
