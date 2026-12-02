module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

set_option linter.style.header false

/-! The 49 zero-one mass-action reactions on three species. -/

@[expose] public section

open scoped BigOperators

namespace ZeroOneCRNT

abbrev Species := Fin 3
abbrev Complex := Fin 8
abbrev Reactant := Fin 7
abbrev State := ℝ × ℝ × ℝ

/-- Complex indices are ∅, A, B, C, AB, AC, BC, ABC, in that order. -/
def present (c : Complex) (i : Species) : Bool :=
  (![![false, false, false], ![true, false, false], ![false, true, false],
     ![false, false, true], ![true, true, false], ![true, false, true],
     ![false, true, true], ![true, true, true]] : Complex → Species → Bool) c i

def reactantComplex (r : Reactant) : Complex := r.castLE (by decide)

def molecularity (c : Complex) : ℕ :=
  ∑ i : Species, if present c i then 1 else 0

theorem reactant_iff_molecularity (c : Complex) :
    (∃ r : Reactant, reactantComplex r = c) ↔ molecularity c ≤ 2 := by
  revert c
  decide

/-- A reactant of molecularity at most two and an arbitrary distinct product. -/
abbrev StdReaction := {e : Reactant × Complex // reactantComplex e.1 ≠ e.2}

theorem standard_reaction_count : Fintype.card StdReaction = 49 := by decide

def coord (u : State) : Species → ℝ := ![u.1, u.2.1, u.2.2]

def fromCoords (v : Species → ℝ) : State := (v 0, v 1, v 2)

@[simp] theorem coord_fromCoords (v : Species → ℝ) (i : Species) :
    coord (fromCoords v) i = v i := by
  fin_cases i <;> rfl

@[simp] theorem fromCoords_coord (u : State) : fromCoords (coord u) = u := rfl

theorem state_ext {u v : State} (h : ∀ i, coord u i = coord v i) : u = v := by
  rw [← fromCoords_coord u, ← fromCoords_coord v, funext h]

def Positive (u : State) : Prop := 0 < u.1 ∧ 0 < u.2.1 ∧ 0 < u.2.2

theorem positive_iff_coord (u : State) : Positive u ↔ ∀ i, 0 < coord u i := by
  constructor
  · rintro ⟨hx, hy, hz⟩ i
    fin_cases i <;> assumption
  · intro h
    exact ⟨h 0, h 1, h 2⟩

def monomial (r : Reactant) (u : State) : ℝ :=
  ![1, u.1, u.2.1, u.2.2, u.1 * u.2.1, u.1 * u.2.2, u.2.1 * u.2.2] r

theorem monomial_eq_mass_action (r : Reactant) (u : State) :
    monomial r u = ∏ i : Species, if present (reactantComplex r) i then coord u i else 1 := by
  fin_cases r <;> simp [Fin.prod_univ_succ, monomial, present, reactantComplex, coord]

/-- Explicit coordinate partial derivatives of the seven reactant monomials. -/
def dMonomial (r : Reactant) (u : State) (j : Species) : ℝ :=
  (![![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1],
     ![u.2.1, u.1, 0], ![u.2.2, 0, u.1], ![0, u.2.2, u.2.1]] :
       Reactant → Species → ℝ) r j

def slice (u : State) (j : Species) (t : ℝ) : State :=
  fromCoords (Function.update (coord u) j t)

theorem monomial_hasDerivAt (r : Reactant) (u : State) (j : Species) :
    HasDerivAt (fun t => monomial r (slice u j t)) (dMonomial r u j) (coord u j) := by
  have affine (t : ℝ) :
      monomial r (slice u j t) = monomial r u + (t - coord u j) * dMonomial r u j := by
    fin_cases r <;> fin_cases j <;>
      simp [monomial, slice, fromCoords, coord, dMonomial] <;> ring
  simp only [affine]
  simpa using (((hasDerivAt_id (coord u j)).sub_const (coord u j)).mul_const
    (dMonomial r u j)).const_add (monomial r u)

def stoich (c : Complex) (i : Species) : ℝ := if present c i then 1 else 0

def net (e : StdReaction) (i : Species) : ℝ :=
  stoich e.val.2 i - stoich (reactantComplex e.val.1) i

/-- Mass-action vector field. Zero rates encode omitted reactions. -/
noncomputable def f (κ : StdReaction → ℝ) (u : State) : State :=
  fromCoords fun i => ∑ e : StdReaction, κ e * net e i * monomial e.val.1 u

/-- Polynomial Jacobian, with rows indexing equations and columns indexing species. -/
noncomputable def J_f (κ : StdReaction → ℝ) (u : State) : Matrix Species Species ℝ :=
  fun i j => ∑ e : StdReaction, κ e * net e i * dMonomial e.val.1 u j

noncomputable def detJ_f (κ : StdReaction → ℝ) (u : State) : ℝ := (J_f κ u).det

theorem J_f_hasDerivAt (κ : StdReaction → ℝ) (u : State) (i j : Species) :
    HasDerivAt (fun t => coord (f κ (slice u j t)) i) (J_f κ u i j) (coord u j) := by
  simp only [f, coord_fromCoords, J_f]
  exact HasDerivAt.fun_sum fun e _ => (monomial_hasDerivAt e.val.1 u j).const_mul _

def IsNondegeneratePosSS (κ : StdReaction → ℝ) (u : State) : Prop :=
  Positive u ∧ f κ u = (0, 0, 0) ∧ detJ_f κ u ≠ 0

/-- Sum independent rate assignments, allowing repeated reactions. -/
noncomputable def liftRates {ι : Type*} [Fintype ι]
    (reaction : ι → StdReaction) (rate : ι → ℝ) (e : StdReaction) : ℝ :=
  ∑ a : ι, if e = reaction a then rate a else 0

theorem sum_liftRates {ι : Type*} [Fintype ι] (reaction : ι → StdReaction)
    (rate : ι → ℝ) (weight : StdReaction → ℝ) :
    ∑ e, liftRates reaction rate e * weight e = ∑ a, rate a * weight (reaction a) := by
  classical
  simp only [liftRates, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

/-- The five reactions ∅ → A, ∅ → B, AB → ∅, ∅ → C, C → ∅. -/
def continuumReaction (a : Fin 5) : StdReaction :=
  (![⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(4, 0), by decide⟩,
      ⟨(0, 3), by decide⟩, ⟨(3, 0), by decide⟩] : Fin 5 → StdReaction) a

/-- Unit rates on the five distinct continuum reactions. -/
noncomputable def continuumRates : StdReaction → ℝ :=
  liftRates continuumReaction (fun _ => 1)

theorem continuumRates_eq (e : StdReaction) :
    continuumRates e = if e ∈ Set.range continuumReaction then 1 else 0 := by
  classical
  have hinj : Function.Injective continuumReaction := by decide
  by_cases h : e ∈ Set.range continuumReaction
  · obtain ⟨a, rfl⟩ := h
    simp [continuumRates, liftRates, hinj.eq_iff]
  · simp only [h, ↓reduceIte, continuumRates, liftRates]
    apply Finset.sum_eq_zero
    intro a _
    simp [show e ≠ continuumReaction a from fun he => h ⟨a, he.symm⟩]

private theorem continuum_f (x y z : ℝ) :
    f continuumRates (x, y, z) = (1 - x * y, 1 - x * y, 1 - z) := by
  apply state_ext
  intro i
  simp only [f, coord_fromCoords, continuumRates, mul_assoc, sum_liftRates, one_mul]
  fin_cases i <;>
    simp [Fin.sum_univ_succ, continuumReaction, net, stoich, present, reactantComplex,
      monomial, coord] <;> ring

private theorem continuum_det (u : State) : detJ_f continuumRates u = 0 := by
  rw [detJ_f, Matrix.det_fin_three]
  simp only [J_f, continuumRates, mul_assoc, sum_liftRates, one_mul]
  simp [Fin.sum_univ_succ, continuumReaction, net, stoich, present, reactantComplex,
    dMonomial]
  ring

theorem degenerate_continuum_example (t : ℝ) (ht : 0 < t) :
    Positive (t, 1 / t, 1) ∧
      f continuumRates (t, 1 / t, 1) = (0, 0, 0) ∧
      detJ_f continuumRates (t, 1 / t, 1) = 0 := by
  refine ⟨⟨ht, one_div_pos.mpr ht, zero_lt_one⟩, ?_, continuum_det _⟩
  rw [continuum_f, mul_one_div_cancel ht.ne', sub_self]

end ZeroOneCRNT
