module

public import ZeroOneCRNT.Reduction

set_option linter.style.header false

/-! The realizable coefficient cone when the product also has molecularity at most two. -/

@[expose] public section

open scoped BigOperators

namespace ZeroOneCRNT

abbrev StdReaction42 := {e : StdReaction // molecularity e.val.2 ≤ 2}

theorem standard_reaction_count42 : Fintype.card StdReaction42 = 42 := by decide

def InCone42 (p : Coeff21) : Prop :=
  row p 0 3 ≤ row p 1 6 + row p 2 6 ∧
  row p 1 3 ≤ row p 0 6 + row p 2 5 ∧
  row p 2 3 ≤ row p 0 5 + row p 1 5

private theorem rowEval_injective {c d : Fin 7 → ℝ}
    (h : ∀ u v w, rowEval c u v w = rowEval d u v w) : c = d := by
  have h0 := h 0 0 0
  have h1 := h 0 1 0
  have h2 := h 0 0 1
  have h3 := h 0 1 1
  have h4 := h 1 0 0
  have h5 := h 1 1 0
  have h6 := h 1 0 1
  simp only [rowEval, numerator, denominator, mul_zero, mul_one, zero_mul, add_zero,
    sub_zero] at h0 h1 h2 h3 h4 h5 h6
  funext k
  fin_cases k
  · exact h0
  · change c 1 = d 1
    linarith
  · change c 2 = d 2
    linarith
  · change c 3 = d 3
    linarith
  · change c 4 = d 4
    linarith
  · change c 5 = d 5
    linarith
  · change c 6 = d 6
    linarith

private theorem rowReactant_surjective (i : Species) : Function.Surjective (rowReactant i) := by
  revert i
  decide

theorem f21_injective : Function.Injective f21 := by
  intro p q h
  have evals (i : Species) : row p i = row q i := by
    apply rowEval_injective
    intro u v w
    have fields (x y z : ℝ) := congrFun h (x, y, z)
    simp only [f21_eq_rows] at fields
    fin_cases i
    · exact congrArg Prod.fst (fields u v w)
    · exact congrArg (fun t : State => t.2.1) (fields v u w)
    · exact congrArg (fun t : State => t.2.2) (fields v w u)
  apply Coeff21.ext
  funext i r
  obtain ⟨k, rfl⟩ := rowReactant_surjective i r
  exact congrFun (evals i) k

/-- The bimolecular reactant indexed by its missing species. -/
def pairReactant (i : Species) : Reactant := ![6, 5, 4] i

def leftRemoved (i : Species) : Species := ![1, 0, 0] i

def rightRemoved (i : Species) : Species := ![2, 2, 1] i

private theorem inCone_iff_pair (p : Coeff21) :
    InCone42 p ↔ ∀ i, p.coeff i (pairReactant i) ≤
      p.coeff (leftRemoved i) (pairReactant i) + p.coeff (rightRemoved i) (pairReactant i) := by
  constructor
  · intro h i
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  · intro h
    exact ⟨h 0, h 1, h 2⟩

private theorem swap_requires_removal (e : StdReaction) (i : Species)
    (hprod : molecularity e.val.2 ≤ 2) (hadd : contributes e i (pairReactant i)) :
    contributes e (leftRemoved i) (pairReactant i) ∨
      contributes e (rightRemoved i) (pairReactant i) := by
  revert e i
  decide

private theorem coeffOfRates_inCone (κ : StdReaction → ℝ) (hκ : ∀ e, 0 ≤ κ e)
    (hs : ∀ e, molecularity e.val.2 > 2 → κ e = 0) :
    InCone42 (coeffOfRates κ hκ) := by
  apply (inCone_iff_pair _).mpr
  intro i
  simp only [coeffOfRates, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e _
  by_cases hprod : molecularity e.val.2 ≤ 2
  · by_cases hadd : contributes e i (pairReactant i)
    · rcases swap_requires_removal e i hprod hadd with hl | hr
      · simp only [hadd, hl, ↓reduceIte, le_add_iff_nonneg_right]
        split <;> simp [hκ]
      · simp only [hadd, hr, ↓reduceIte, le_add_iff_nonneg_left]
        split <;> simp [hκ]
    · simp only [hadd, ↓reduceIte]
      apply add_nonneg <;> split <;> simp [hκ]
  · simp [hs e (lt_of_not_ge hprod)]

private noncomputable def leftShare (p : Coeff21) (i : Species) : ℝ :=
  min (p.coeff i (pairReactant i)) (p.coeff (leftRemoved i) (pairReactant i))

private noncomputable def rightShare (p : Coeff21) (i : Species) : ℝ :=
  p.coeff i (pairReactant i) - leftShare p i

private theorem shares (p : Coeff21) (h : InCone42 p) (i : Species) :
    0 ≤ leftShare p i ∧ 0 ≤ rightShare p i ∧
      leftShare p i ≤ p.coeff (leftRemoved i) (pairReactant i) ∧
      rightShare p i ≤ p.coeff (rightRemoved i) (pairReactant i) := by
  refine ⟨le_min (p.nonneg _ _) (p.nonneg _ _), sub_nonneg.mpr (min_le_left _ _),
    min_le_right _ _, ?_⟩
  unfold rightShare leftShare
  rcases le_total (p.coeff i (pairReactant i)) (p.coeff (leftRemoved i) (pairReactant i)) with
    hl | hr
  · rw [min_eq_left hl, sub_self]
    exact p.nonneg _ _
  · rw [min_eq_right hr, sub_le_iff_le_add, add_comm]
    exact (inCone_iff_pair p).mp h i

private def swap (a : Species × Fin 2) : StdReaction :=
  (![![⟨(6, 5), by decide⟩, ⟨(6, 4), by decide⟩],
     ![⟨(5, 6), by decide⟩, ⟨(5, 4), by decide⟩],
     ![⟨(4, 6), by decide⟩, ⟨(4, 5), by decide⟩]] : Species → Fin 2 → StdReaction) a.1 a.2

private theorem swap_molecularity : ∀ a, molecularity (swap a).val.2 ≤ 2 := by decide

private theorem basis_molecularity (i : Species) (r : Reactant) (hr : r ≠ pairReactant i) :
    molecularity (basisReaction (i, r)).val.2 ≤ 2 := by
  revert i r
  decide

private noncomputable def correction (p : Coeff21) (i : Species) (r : Reactant) : ℝ :=
  (![![0, 0, 0, 0, leftShare p 2, leftShare p 1, 0],
     ![0, 0, 0, 0, rightShare p 2, 0, leftShare p 0],
     ![0, 0, 0, 0, 0, rightShare p 1, rightShare p 0]] : Species → Reactant → ℝ) i r

private theorem correction_le (p : Coeff21) (h : InCone42 p) (i : Species) (r : Reactant) :
    correction p i r ≤ p.coeff i r := by
  have h0 := (shares p h 0).2.2
  have h1 := (shares p h 1).2.2
  have h2 := (shares p h 2).2.2
  fin_cases i <;> fin_cases r <;>
    first | exact p.nonneg _ _ | exact h0.1 | exact h0.2 |
      exact h1.1 | exact h1.2 | exact h2.1 | exact h2.2

private noncomputable def baseRate (p : Coeff21) (a : Species × Reactant) : ℝ :=
  if a.2 = pairReactant a.1 then 0 else p.coeff a.1 a.2 - correction p a.1 a.2

private noncomputable def swapRate (p : Coeff21) (a : Species × Fin 2) : ℝ :=
  ![leftShare p a.1, rightShare p a.1] a.2

private noncomputable def restrictedRates (p : Coeff21) (e : StdReaction) : ℝ :=
  liftRates basisReaction (baseRate p) e + liftRates swap (swapRate p) e

private theorem restrictedRates_nonneg (p : Coeff21) (h : InCone42 p) (e : StdReaction) :
    0 ≤ restrictedRates p e := by
  unfold restrictedRates liftRates
  apply add_nonneg <;> apply Finset.sum_nonneg <;> intro a _
  · have hc := correction_le p h a.1 a.2
    split
    · unfold baseRate
      split
      · rfl
      · exact sub_nonneg.mpr hc
    · rfl
  · split
    · obtain ⟨i, k⟩ := a
      fin_cases k
      · exact (shares p h i).1
      · exact (shares p h i).2.1
    · rfl

private theorem restrictedRates_support (p : Coeff21) (e : StdReaction)
    (he : molecularity e.val.2 > 2) : restrictedRates p e = 0 := by
  unfold restrictedRates liftRates
  have hb : (∑ a : Species × Reactant, if e = basisReaction a then baseRate p a else 0) = 0 := by
    apply Finset.sum_eq_zero
    rintro ⟨i, r⟩ _
    split
    · rename_i heq
      have hr : r = pairReactant i := by
        by_contra hn
        exact (not_le_of_gt he) (heq ▸ basis_molecularity i r hn)
      simp [baseRate, hr]
    · rfl
  have hs : (∑ a : Species × Fin 2, if e = swap a then swapRate p a else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    split
    · rename_i heq
      exact False.elim ((not_le_of_gt he) (heq ▸ swap_molecularity a))
    · rfl
  rw [hb, hs, add_zero]

private def swapChanges (a : Species × Fin 2) (i : Species) (r : Reactant) : Prop :=
  r = pairReactant a.1 ∧ (i = a.1 ∨ i = ![leftRemoved a.1, rightRemoved a.1] a.2)

private instance (a : Species × Fin 2) (i : Species) (r : Reactant) :
    Decidable (swapChanges a i r) := inferInstanceAs (Decidable (_ ∧ _))

private theorem swap_contributes (a : Species × Fin 2) (i : Species) (r : Reactant) :
    contributes (swap a) i r ↔ swapChanges a i r := by
  revert a i r
  unfold swapChanges
  decide

private theorem restrictedRates_roundtrip (p : Coeff21) (h : InCone42 p) :
    coeffOfRates (restrictedRates p) (restrictedRates_nonneg p h) = p := by
  apply Coeff21.ext
  funext i r
  change (∑ e : StdReaction, if contributes e i r then restrictedRates p e else 0) = _
  calc
    _ = ∑ e : StdReaction, restrictedRates p e * (if contributes e i r then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro e _
      split <;> simp
    _ = baseRate p (i, r) +
        ∑ a : Species × Fin 2, if swapChanges a i r then swapRate p a else 0 := by
      simp only [restrictedRates, add_mul, Finset.sum_add_distrib, sum_liftRates]
      simp [basisReaction_contributes, swap_contributes, mul_ite]
    _ = p.coeff i r := by
      fin_cases i <;> fin_cases r <;>
        simp [baseRate, correction, swapRate, swapChanges, pairReactant, leftRemoved, rightRemoved,
          Fintype.sum_prod_type, Fin.sum_univ_succ, rightShare]

theorem equiv_42_cone (p : Coeff21) :
    (∃ κ : StdReaction → ℝ, (∀ e, 0 ≤ κ e) ∧
      (∀ e, molecularity e.val.2 > 2 → κ e = 0) ∧ f κ = f21 p ∧ J_f κ = J21 p) ↔ InCone42 p := by
  constructor
  · rintro ⟨κ, hκ, hs, hf, _⟩
    have hc := f21_injective ((coeffOfRates_agrees κ hκ).1.trans hf)
    exact hc ▸ coeffOfRates_inCone κ hκ hs
  · intro hp
    have hc := coeffOfRates_agrees (restrictedRates p) (restrictedRates_nonneg p hp)
    rw [restrictedRates_roundtrip p hp] at hc
    exact ⟨restrictedRates p, restrictedRates_nonneg p hp, restrictedRates_support p, hc.1.symm,
      hc.2.symm⟩

end ZeroOneCRNT
