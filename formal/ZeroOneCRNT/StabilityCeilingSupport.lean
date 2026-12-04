module

public import ZeroOneCRNT.StabilityCeilingGraph
public import ZeroOneCRNT.Cone42

set_option linter.style.header false

/-! Which filled source supports give a positive graph on the entire axis. -/

@[expose] public section

namespace ZeroOneCRNT.StabilityCeilingSupport

open StabilityCeilingFiber StabilityCeilingGraph

/-- A filled support has all coefficient magnitudes allowed by its sources
strictly positive, and all other coefficients zero. -/
def FilledSupport (p : Coeff21) (S : Finset Reactant) : Prop :=
  ∀ i r, 0 < p.coeff i r ↔ r ∈ S

private theorem nonneg_add_pos_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 < a + b ↔ 0 < a ∨ 0 < b := by
  constructor
  · intro h
    by_contra! hn
    linarith only [h, hn.1, hn.2]
  · rintro (h | h)
    · exact add_pos_of_pos_of_nonneg h hb
    · exact add_pos_of_nonneg_of_pos ha h

private theorem affine_pos_iff (p : Coeff21) (S : Finset Reactant) (hp : FilledSupport p S)
    (i : Species) (j k : Fin 7) {z : ℝ} (hz : 0 < z) :
    0 < row p i j + row p i k * z ↔ rowReactant i j ∈ S ∨ rowReactant i k ∈ S := by
  have hn (j : Fin 7) : 0 ≤ row p i j := p.nonneg _ _
  rw [nonneg_add_pos_iff (hn j) (mul_nonneg (hn k) hz.le), mul_pos_iff]
  simp only [hz, and_true, not_lt_of_ge hz.le, and_false, or_false, row, hp i]

/-- The source conditions for the two first-row elimination coefficients in
the physical order `(x,y,z)`. Reactant numbers are `0,x,y,z,xy,xz,yz`. -/
theorem filledSupport_K0_K2_iff (p : Coeff21) (S : Finset Reactant) (hp : FilledSupport p S)
    {z : ℝ} (hz : 0 < z) :
    (0 < K0 (ofCoeff21 p z) ↔ (0 ∈ S ∨ 3 ∈ S) ∧ (1 ∈ S ∨ 5 ∈ S)) ∧
      (0 < K2 (ofCoeff21 p z) ↔ 4 ∈ S ∧ (2 ∈ S ∨ 6 ∈ S)) := by
  have hn (i : Species) (k : Fin 7) : 0 ≤ row p i k := p.nonneg _ _
  have ha (i : Species) (j k : Fin 7) : 0 ≤ row p i j + row p i k * z :=
    add_nonneg (hn i j) (mul_nonneg (hn i k) hz.le)
  have hmul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 < a * b ↔ 0 < a ∧ 0 < b := by
    rw [mul_pos_iff]
    simp [not_lt_of_ge ha, not_lt_of_ge hb]
  constructor
  · unfold K0 ofCoeff21
    rw [nonneg_add_pos_iff (mul_nonneg (ha 1 0 2) (ha 0 4 6))
      (mul_nonneg (ha 1 1 3) (ha 0 0 2)), hmul (ha 1 0 2) (ha 0 4 6),
      hmul (ha 1 1 3) (ha 0 0 2)]
    simp only [affine_pos_iff p S hp _ _ _ hz]
    change ((0 ∈ S ∨ 3 ∈ S) ∧ (1 ∈ S ∨ 5 ∈ S)) ∨
      ((1 ∈ S ∨ 5 ∈ S) ∧ (0 ∈ S ∨ 3 ∈ S)) ↔ _
    tauto
  · unfold K2 ofCoeff21
    rw [nonneg_add_pos_iff (mul_nonneg (hn 0 5) (ha 1 4 6))
      (mul_nonneg (hn 1 5) (ha 0 1 3)), hmul (hn 0 5) (ha 1 4 6),
      hmul (hn 1 5) (ha 0 1 3)]
    rw [affine_pos_iff p S hp 1 4 6 hz, affine_pos_iff p S hp 0 1 3 hz]
    simp only [row, hp 0, hp 1]
    change (4 ∈ S ∧ (2 ∈ S ∨ 6 ∈ S)) ∨ (4 ∈ S ∧ (2 ∈ S ∨ 6 ∈ S)) ↔ _
    tauto

/-- The largest supports admit a fixed coordinate for which the tests hold.
The two other coordinates are taken in their original order. -/
def eligibleAxis (S : Finset Reactant) (z : Species) : Prop :=
  let x := (![1, 0, 0] : Species → Species) z
  let y := (![2, 2, 1] : Species → Species) z
  (0 ∈ S ∨ rowReactant z 4 ∈ S) ∧
    (rowReactant x 4 ∈ S ∨ pairReactant y ∈ S) ∧
    pairReactant z ∈ S ∧ (rowReactant y 4 ∈ S ∨ pairReactant x ∈ S)

instance (S : Finset Reactant) (z : Species) : Decidable (eligibleAxis S z) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

set_option maxRecDepth 4096 in
/-- Kernel-evaluated coverage for all five-, six-, and seven-source supports. -/
theorem exists_eligibleAxis_of_card_ge_five :
    ∀ S : Finset Reactant, 5 ≤ S.card → ∃ z : Species, eligibleAxis S z := by decide

end ZeroOneCRNT.StabilityCeilingSupport
