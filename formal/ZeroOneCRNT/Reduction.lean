module

public import ZeroOneCRNT.Basic

set_option linter.style.header false

/-!
# Exact reductions of the three-species zero-one mass-action system

The first reduction preserves the entire vector field. Normalization rescales
coordinates and equations independently. Elimination parametrizes steady states
by their last two coordinates. The last two reductions preserve nondegeneracy
but do not in general preserve dynamical stability or Jacobian eigenvalues.
-/

@[expose] public section

open scoped BigOperators

namespace ZeroOneCRNT

/-- Coefficient magnitudes, indexed by the equation's species and the monomial's
reactant. The reactant determines the sign: consumption requires the species
to be present in the reactant, and production requires it to be absent. -/
@[ext] structure Coeff21 where
  coeff : Species → Reactant → ℝ
  nonneg : ∀ i r, 0 ≤ coeff i r

def consumes (i : Species) (r : Reactant) : Bool := present (reactantComplex r) i

def signed (p : Coeff21) (i : Species) (r : Reactant) : ℝ :=
  if consumes i r then -p.coeff i r else p.coeff i r

noncomputable def f21 (p : Coeff21) (u : State) : State :=
  fromCoords fun i => ∑ r, signed p i r * monomial r u

noncomputable def J21 (p : Coeff21) (u : State) : Matrix Species Species ℝ :=
  fun i j => ∑ r, signed p i r * dMonomial r u j

noncomputable def detJ21 (p : Coeff21) (u : State) : ℝ := (J21 p u).det

theorem J21_hasDerivAt (p : Coeff21) (u : State) (i j : Species) :
    HasDerivAt (fun t => coord (f21 p (slice u j t)) i) (J21 p u i j) (coord u j) := by
  simp only [f21, coord_fromCoords, J21]
  exact HasDerivAt.fun_sum fun r _ => (monomial_hasDerivAt r u j).const_mul _

def IsPosSS21 (p : Coeff21) (u : State) : Prop :=
  Positive u ∧ f21 p u = (0, 0, 0)

def IsNondegeneratePosSS21 (p : Coeff21) (u : State) : Prop :=
  IsPosSS21 p u ∧ detJ21 p u ≠ 0

/-- Lookup for the standard coefficient order a₀…a₆, b₀…b₆, c₀…c₆. -/
def rowReactant (i : Species) (k : Fin 7) : Reactant :=
  (![![0, 2, 3, 6, 1, 4, 5], ![0, 1, 3, 5, 2, 4, 6], ![0, 1, 2, 4, 3, 5, 6]] :
    Species → Fin 7 → Reactant) i k

def row (p : Coeff21) (i : Species) (k : Fin 7) : ℝ := p.coeff i (rowReactant i k)

def numerator (c : Fin 7 → ℝ) (v w : ℝ) : ℝ :=
  c 0 + c 1 * v + c 2 * w + c 3 * v * w

def denominator (c : Fin 7 → ℝ) (v w : ℝ) : ℝ :=
  c 4 + c 5 * v + c 6 * w

def rowEval (c : Fin 7 → ℝ) (u v w : ℝ) : ℝ :=
  numerator c v w - u * denominator c v w

theorem f21_eq_rows (p : Coeff21) (x y z : ℝ) :
    f21 p (x, y, z) =
      (rowEval (row p 0) x y z, rowEval (row p 1) y x z, rowEval (row p 2) z x y) := by
  apply state_ext
  intro i
  simp only [f21, coord_fromCoords]
  fin_cases i <;>
    simp [Fin.sum_univ_succ, signed, consumes, present, reactantComplex, monomial,
      rowEval, numerator, denominator, row, rowReactant, coord] <;> ring

section ReactionReduction

/-- A reaction contributes to a coefficient when it has the matching reactant
and changes the indicated species. -/
def contributes (e : StdReaction) (i : Species) (r : Reactant) : Prop :=
  e.val.1 = r ∧ present e.val.2 i ≠ consumes i r

instance (e : StdReaction) (i : Species) (r : Reactant) : Decidable (contributes e i r) :=
  inferInstanceAs (Decidable (_ ∧ _))

noncomputable def coeffOfRates (κ : StdReaction → ℝ) (hκ : ∀ e, 0 ≤ κ e) : Coeff21 where
  coeff i r := ∑ e : StdReaction, if contributes e i r then κ e else 0
  nonneg i r := Finset.sum_nonneg fun e _ => by split <;> simp [hκ]

private theorem signed_coeffOfRates (κ : StdReaction → ℝ) (hκ : ∀ e, 0 ≤ κ e)
    (i : Species) (r : Reactant) :
    signed (coeffOfRates κ hκ) i r =
      ∑ e : StdReaction, if e.val.1 = r then κ e * net e i else 0 := by
  classical
  simp only [signed, coeffOfRates]
  split <;> rename_i hr
  · rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro e _
    by_cases he : e.val.1 = r
    · have ht : present (reactantComplex r) i = true := hr
      cases hp : present e.val.2 i <;>
        simp [contributes, net, stoich, he, consumes, ht, hp]
    · simp [contributes, he]
  · have ht : present (reactantComplex r) i = false := Bool.eq_false_iff.mpr hr
    apply Finset.sum_congr rfl
    intro e _
    by_cases he : e.val.1 = r
    · cases hp : present e.val.2 i <;>
        simp [contributes, net, stoich, he, consumes, ht, hp]
    · simp [contributes, he]

private theorem sum_by_reactant (w : StdReaction → ℝ) (g : Reactant → ℝ) :
    (∑ r, (∑ e : StdReaction, if e.val.1 = r then w e else 0) * g r) =
      ∑ e : StdReaction, w e * g e.val.1 := by
  classical
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

theorem coeffOfRates_agrees (κ : StdReaction → ℝ) (hκ : ∀ e, 0 ≤ κ e) :
    f21 (coeffOfRates κ hκ) = f κ ∧ J21 (coeffOfRates κ hκ) = J_f κ := by
  constructor
  · funext u
    apply state_ext
    intro i
    simp only [f21, f, coord_fromCoords, signed_coeffOfRates]
    exact sum_by_reactant _ _
  · funext u i j
    simp only [J21, J_f, signed_coeffOfRates]
    exact sum_by_reactant _ _

theorem sound_49_to_21 (κ : StdReaction → ℝ) (hκ : ∀ e, 0 ≤ κ e) :
    ∃ p : Coeff21, f21 p = f κ ∧ J21 p = J_f κ :=
  ⟨coeffOfRates κ hκ, coeffOfRates_agrees κ hκ⟩

/-- Product obtained by flipping the bit of exactly the indicated species. -/
def flipProduct (i : Species) (r : Reactant) : Complex :=
  (![![1, 0, 4, 5, 2, 3, 7], ![2, 4, 0, 6, 1, 7, 3], ![3, 5, 6, 0, 7, 1, 2]] :
    Species → Reactant → Complex) i r

theorem flipProduct_ne (i : Species) (r : Reactant) :
    reactantComplex r ≠ flipProduct i r := by
  revert i r
  decide

def basisReaction (a : Species × Reactant) : StdReaction :=
  ⟨(a.2, flipProduct a.1 a.2), flipProduct_ne a.1 a.2⟩

theorem basisReaction_injective : Function.Injective basisReaction := by decide

theorem basisReaction_contributes (a : Species × Reactant) (i : Species) (r : Reactant) :
    contributes (basisReaction a) i r ↔ a = (i, r) := by
  revert a i r
  decide

/-- A rate vector supported on the 21 reactions that each change a single species. -/
noncomputable def ratesOfCoeff (p : Coeff21) : StdReaction → ℝ :=
  liftRates basisReaction (fun a => p.coeff a.1 a.2)

theorem ratesOfCoeff_basisReaction (p : Coeff21) (a : Species × Reactant) :
    ratesOfCoeff p (basisReaction a) = p.coeff a.1 a.2 := by
  simp [ratesOfCoeff, liftRates, basisReaction_injective.eq_iff]

theorem ratesOfCoeff_nonneg (p : Coeff21) (e : StdReaction) :
    0 ≤ ratesOfCoeff p e := by
  unfold ratesOfCoeff liftRates
  apply Finset.sum_nonneg
  intro a _
  split <;> simp [p.nonneg]

theorem ratesOfCoeff_support (p : Coeff21) (e : StdReaction)
    (he : e ∉ Set.range basisReaction) : ratesOfCoeff p e = 0 := by
  unfold ratesOfCoeff liftRates
  apply Finset.sum_eq_zero
  intro a _
  simp [show e ≠ basisReaction a from fun h => he ⟨a, h.symm⟩]

private theorem coeff_roundtrip (p : Coeff21) :
    coeffOfRates (ratesOfCoeff p) (ratesOfCoeff_nonneg p) = p := by
  apply Coeff21.ext
  funext i r
  change (∑ e : StdReaction, if contributes e i r then ratesOfCoeff p e else 0) = _
  calc
    _ = ∑ e : StdReaction, ratesOfCoeff p e * (if contributes e i r then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro e _
      split <;> simp
    _ = p.coeff i r := by
      unfold ratesOfCoeff
      rw [sum_liftRates]
      simp [basisReaction_contributes, mul_ite]

theorem ratesOfCoeff_agrees (p : Coeff21) :
    f (ratesOfCoeff p) = f21 p ∧ J_f (ratesOfCoeff p) = J21 p := by
  have h := coeffOfRates_agrees (ratesOfCoeff p) (ratesOfCoeff_nonneg p)
  rw [coeff_roundtrip p] at h
  exact ⟨h.1.symm, h.2.symm⟩

theorem surjective_21_to_49 (p : Coeff21) :
    ∃ κ : StdReaction → ℝ, (∀ e, 0 ≤ κ e) ∧
      (∀ e, e ∉ Set.range basisReaction → κ e = 0) ∧ f κ = f21 p ∧ J_f κ = J21 p :=
  ⟨ratesOfCoeff p, ratesOfCoeff_nonneg p, ratesOfCoeff_support p, ratesOfCoeff_agrees p⟩

end ReactionReduction

section Normalization

def unitState : State := (1, 1, 1)

/-- The sum of the production terms (`negative = false`) or consumption
magnitudes (`negative = true`), evaluated at the given state. -/
noncomputable def groupSum (p : Coeff21) (u : State) (i : Species) (negative : Bool) : ℝ :=
  ∑ r, if consumes i r = negative then p.coeff i r * monomial r u else 0

noncomputable def positiveSum (p : Coeff21) (u : State) (i : Species) : ℝ :=
  groupSum p u i false

noncomputable def negativeSum (p : Coeff21) (u : State) (i : Species) : ℝ :=
  groupSum p u i true

private theorem monomial_pos {u : State} (hu : Positive u) (r : Reactant) :
    0 < monomial r u := by
  obtain ⟨hx, hy, hz⟩ := hu
  fin_cases r <;> simp [monomial, hx, hy, hz]

private theorem groupSum_pos_iff (p : Coeff21) {u : State} (hu : Positive u)
    (i : Species) (negative : Bool) :
    0 < groupSum p u i negative ↔ ∃ r, consumes i r = negative ∧ 0 < p.coeff i r := by
  have hn (r : Reactant) :
      0 ≤ if consumes i r = negative then p.coeff i r * monomial r u else 0 := by
    split
    · exact mul_nonneg (p.nonneg i r) (monomial_pos hu r).le
    · exact le_rfl
  rw [groupSum, Finset.sum_pos_iff_of_nonneg (fun r _ => hn r)]
  simp only [Finset.mem_univ, true_and]
  apply exists_congr
  intro r
  by_cases h : consumes i r = negative <;>
    simp [h, mul_pos_iff_of_pos_right (monomial_pos hu r)]

theorem coord_f21_eq_sums (p : Coeff21) (u : State) (i : Species) :
    coord (f21 p u) i = positiveSum p u i - negativeSum p u i := by
  simp only [f21, coord_fromCoords, positiveSum, negativeSum, groupSum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro r _
  cases h : consumes i r <;> simp [signed, h]

/-- A nonzero determinant rules out a completely absent equation, even on
boundary strata. At a steady state the two groups of each row must balance. -/
theorem nondeg_pos_ss_implies_pos_sums (p : Coeff21) (u₀ : State)
    (hu : IsNondegeneratePosSS21 p u₀) :
    ∀ i, 0 < positiveSum p u₀ i ∧ 0 < negativeSum p u₀ i ∧
      positiveSum p u₀ i = negativeSum p u₀ i := by
  intro i
  obtain ⟨⟨hpos, hss⟩, hdet⟩ := hu
  have balance : positiveSum p u₀ i = negativeSum p u₀ i := by
    apply sub_eq_zero.mp
    rw [← coord_f21_eq_sums, hss]
    fin_cases i <;> rfl
  have hex : ∃ r, 0 < p.coeff i r := by
    by_contra! h
    have hz (r : Reactant) : p.coeff i r = 0 := le_antisymm (h r) (p.nonneg i r)
    apply hdet
    apply Matrix.det_eq_zero_of_row_eq_zero i
    intro j
    simp [J21, signed, hz]
  obtain ⟨r, hr⟩ := hex
  have hgroup : 0 < groupSum p u₀ i (consumes i r) :=
    (groupSum_pos_iff p hpos i (consumes i r)).mpr ⟨r, rfl, hr⟩
  cases h : consumes i r
  · rw [h] at hgroup
    exact ⟨hgroup, balance ▸ hgroup, balance⟩
  · rw [h] at hgroup
    exact ⟨balance.symm ▸ hgroup, hgroup, balance⟩

/-- The three production groups sum to one, as do the three consumption
groups. The sums at the unit state are unweighted coefficient sums. -/
structure Norm15 extends Coeff21 where
  pos_one : ∀ i, positiveSum toCoeff21 unitState i = 1
  neg_one : ∀ i, negativeSum toCoeff21 unitState i = 1

theorem norm15_row_sums (q : Norm15) (i : Species) :
    numerator (row q.toCoeff21 i) 1 1 = 1 ∧ denominator (row q.toCoeff21 i) 1 1 = 1 := by
  have hp := q.pos_one i
  have hn := q.neg_one i
  fin_cases i <;>
    simp [positiveSum, negativeSum, groupSum, Fin.sum_univ_succ, consumes, present,
      reactantComplex, monomial, unitState, numerator, denominator, row, rowReactant] at hp hn ⊢ <;>
    constructor <;> linarith

noncomputable def normalizeState (s u : State) : State :=
  (u.1 / s.1, u.2.1 / s.2.1, u.2.2 / s.2.2)

def scaleState (s u : State) : State :=
  (s.1 * u.1, s.2.1 * u.2.1, s.2.2 * u.2.2)

theorem scale_normalize (s u : State) (hs : Positive s) :
    scaleState s (normalizeState s u) = u := by
  obtain ⟨hx, hy, hz⟩ := hs
  obtain ⟨x, y, z⟩ := u
  simp [scaleState, normalizeState, mul_div_cancel₀, hx.ne', hy.ne', hz.ne']

theorem normalize_scale (s u : State) (hs : Positive s) :
    normalizeState s (scaleState s u) = u := by
  obtain ⟨hx, hy, hz⟩ := hs
  obtain ⟨x, y, z⟩ := u
  simp [normalizeState, scaleState, mul_div_cancel_left₀, hx.ne', hy.ne', hz.ne']

/-- Diagonal change of coordinates on the entire positive orthant. -/
noncomputable def diagonalScaling (s : State) (hs : Positive s) :
    {u : State // Positive u} ≃ {u : State // Positive u} where
  toFun u := ⟨normalizeState s u, div_pos u.property.1 hs.1,
    div_pos u.property.2.1 hs.2.1, div_pos u.property.2.2 hs.2.2⟩
  invFun u := ⟨scaleState s u, mul_pos hs.1 u.property.1,
    mul_pos hs.2.1 u.property.2.1, mul_pos hs.2.2 u.property.2.2⟩
  left_inv u := Subtype.ext (scale_normalize s u hs)
  right_inv u := Subtype.ext (normalize_scale s u hs)

private theorem monomial_scale (r : Reactant) (s u : State) :
    monomial r (scaleState s u) = monomial r s * monomial r u := by
  fin_cases r <;> simp [monomial, scaleState] <;> ring

private theorem dMonomial_scale (r : Reactant) (s u : State) (j : Species) :
    monomial r s * dMonomial r u j = coord s j * dMonomial r (scaleState s u) j := by
  fin_cases r <;> fin_cases j <;> simp [monomial, dMonomial, coord, scaleState] <;> ring

private noncomputable def rescale (p : Coeff21) (s : State) (hs : Positive s)
    (hS : ∀ i, 0 < positiveSum p s i) : Coeff21 where
  coeff i r := p.coeff i r * monomial r s / positiveSum p s i
  nonneg i r := div_nonneg (mul_nonneg (p.nonneg i r) (monomial_pos hs r).le) (hS i).le

private theorem groupSum_rescale (p : Coeff21) (s : State) (hs : Positive s)
    (hS : ∀ i, 0 < positiveSum p s i) (i : Species) (b : Bool) :
    groupSum (rescale p s hs hS) unitState i b = groupSum p s i b / positiveSum p s i := by
  rw [groupSum, groupSum, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r _
  have hunit : monomial r unitState = 1 := by fin_cases r <;> simp [monomial, unitState]
  by_cases h : consumes i r = b <;> simp [rescale, h, hunit, div_eq_mul_inv]

private theorem signed_rescale (p : Coeff21) (s : State) (hs : Positive s)
    (hS : ∀ i, 0 < positiveSum p s i) (i : Species) (r : Reactant) :
    signed (rescale p s hs hS) i r =
      (positiveSum p s i)⁻¹ * (signed p i r * monomial r s) := by
  cases h : consumes i r <;> simp [signed, rescale, h, div_eq_mul_inv, mul_comm]

private theorem f21_rescale (p : Coeff21) (s : State) (hs : Positive s)
    (hS : ∀ i, 0 < positiveSum p s i) (u : State) (i : Species) :
    coord (f21 (rescale p s hs hS) u) i =
      (positiveSum p s i)⁻¹ * coord (f21 p (scaleState s u)) i := by
  simp only [f21, coord_fromCoords, Finset.mul_sum, signed_rescale, monomial_scale]
  apply Finset.sum_congr rfl
  intro r _
  ring

private theorem J21_rescale (p : Coeff21) (s : State) (hs : Positive s)
    (hS : ∀ i, 0 < positiveSum p s i) (u : State) :
    J21 (rescale p s hs hS) u =
      Matrix.diagonal (fun i => (positiveSum p s i)⁻¹) *
        J21 p (scaleState s u) * Matrix.diagonal (coord s) := by
  ext i j
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, J21, Finset.mul_sum, Finset.sum_mul,
    signed_rescale]
  apply Finset.sum_congr rfl
  intro r _
  rw [mul_assoc ((positiveSum p s i)⁻¹), mul_assoc (signed p i r), dMonomial_scale]
  ring

/-- The determinant multiplier is the product of the concentration scales
divided by the product of the positive row sums. -/
noncomputable def jacobianFactor (p : Coeff21) (s : State) : ℝ :=
  (∏ j : Species, coord s j) / (∏ i : Species, positiveSum p s i)

theorem norm_21_to_15 (p : Coeff21) (u₀ : State) (hu : IsNondegeneratePosSS21 p u₀) :
    ∃ q : Norm15, normalizeState u₀ u₀ = unitState ∧
      (∃ e : {u // IsPosSS21 p u} ≃ {u // IsPosSS21 q.toCoeff21 u},
        ∀ u, (e u).val = normalizeState u₀ u.val) ∧
      0 < jacobianFactor p u₀ ∧
      ∀ u, detJ21 q.toCoeff21 (normalizeState u₀ u) = jacobianFactor p u₀ * detJ21 p u := by
  have hs := hu.1.1
  have sums := nondeg_pos_ss_implies_pos_sums p u₀ hu
  have hS (i : Species) := (sums i).1
  let q : Norm15 :=
    { toCoeff21 := rescale p u₀ hs hS
      pos_one := fun i => by
        rw [positiveSum, groupSum_rescale]
        exact div_self (hS i).ne'
      neg_one := fun i => by
        rw [negativeSum, groupSum_rescale]
        exact (div_eq_iff (hS i).ne').mpr (by simpa [negativeSum] using (sums i).2.2.symm) }
  have hf (u : State) : f21 q.toCoeff21 u = (0, 0, 0) ↔ f21 p (scaleState u₀ u) = (0, 0, 0) := by
    have hz (i : Species) : coord (0, 0, 0) i = 0 := by fin_cases i <;> rfl
    change f21 (rescale p u₀ hs hS) u = (0, 0, 0) ↔ _
    constructor
    · intro h
      apply state_ext
      intro i
      have hc := f21_rescale p u₀ hs hS u i
      rw [h, hz] at hc
      exact (mul_eq_zero.mp hc.symm).resolve_left (inv_ne_zero (hS i).ne') |>.trans (hz i).symm
    · intro h
      apply state_ext
      intro i
      rw [f21_rescale p u₀ hs hS, h, hz, mul_zero]
  refine ⟨q, ?_, ?_, ?_, ?_⟩
  · obtain ⟨hx, hy, hz⟩ := hs
    simp [normalizeState, unitState, div_self, hx.ne', hy.ne', hz.ne']
  · let Φ := diagonalScaling u₀ hs
    refine ⟨{
      toFun := fun u => ⟨Φ ⟨u.val, u.property.1⟩, (Φ ⟨u.val, u.property.1⟩).property,
        (hf _).mpr (by simpa [Φ, diagonalScaling, scale_normalize u₀ u.val hs] using u.property.2)⟩
      invFun := fun v => ⟨Φ.symm ⟨v.val, v.property.1⟩, (Φ.symm ⟨v.val, v.property.1⟩).property,
        (hf _).mp v.property.2⟩
      left_inv := fun u => Subtype.ext (scale_normalize u₀ u.val hs)
      right_inv := fun v => Subtype.ext (normalize_scale u₀ v.val hs) }, fun _ => rfl⟩
  · exact div_pos
      (Finset.prod_pos fun j _ => (positive_iff_coord u₀).mp hs j)
      (Finset.prod_pos fun i _ => hS i)
  · intro u
    change detJ21 (rescale p u₀ hs hS) (normalizeState u₀ u) = _
    rw [detJ21, J21_rescale, scale_normalize u₀ u hs, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_diagonal, Matrix.det_diagonal, Finset.prod_inv_distrib]
    unfold jacobianFactor detJ21
    ring

end Normalization

section Elimination

/-- A polynomial affine in each of the two remaining variables. -/
structure Bilinear where
  constant : ℝ
  yCoeff : ℝ
  zCoeff : ℝ
  yzCoeff : ℝ

def Bilinear.eval (b : Bilinear) (y z : ℝ) : ℝ :=
  b.constant + b.yCoeff * y + b.zCoeff * z + b.yzCoeff * y * z

def Bilinear.partial (b : Bilinear) (y z : ℝ) (j : Fin 2) : ℝ :=
  ![b.yCoeff + b.yzCoeff * z, b.zCoeff + b.yzCoeff * y] j

def planeCoord (y z : ℝ) : Fin 2 → ℝ := ![y, z]

def planeSlice (y z : ℝ) (j : Fin 2) (t : ℝ) : ℝ × ℝ :=
  ![(t, z), (y, t)] j

theorem Bilinear.hasDerivAt (b : Bilinear) (y z : ℝ) (j : Fin 2) :
    HasDerivAt (fun t => b.eval (planeSlice y z j t).1 (planeSlice y z j t).2)
      (b.partial y z j) (planeCoord y z j) := by
  have affine (t : ℝ) :
      b.eval (planeSlice y z j t).1 (planeSlice y z j t).2 =
        b.eval y z + (t - planeCoord y z j) * b.partial y z j := by
    fin_cases j <;> simp [planeSlice, planeCoord, Bilinear.eval, Bilinear.partial] <;> ring
  simp only [affine]
  simpa using (((hasDerivAt_id (planeCoord y z j)).sub_const (planeCoord y z j)).mul_const
    (b.partial y z j)).const_add (b.eval y z)

def numeratorPoly (p : Coeff21) : Bilinear :=
  ⟨row p 0 0, row p 0 1, row p 0 2, row p 0 3⟩

def denominatorPoly (p : Coeff21) : Bilinear :=
  ⟨row p 0 4, row p 0 5, row p 0 6, 0⟩

def N1 (p : Coeff21) (y z : ℝ) : ℝ := (numeratorPoly p).eval y z

def D1 (p : Coeff21) (y z : ℝ) : ℝ := (denominatorPoly p).eval y z

noncomputable def solveX (p : Coeff21) (y z : ℝ) : ℝ := N1 p y z / D1 p y z

/-- Constant and linear coefficients in x of the last two equations. -/
def xFree (p : Coeff21) (i : Fin 2) : Bilinear :=
  (![⟨row p 1 0, -row p 1 4, row p 1 2, -row p 1 6⟩,
     ⟨row p 2 0, row p 2 2, -row p 2 4, -row p 2 6⟩] : Fin 2 → Bilinear) i

def xLinear (p : Coeff21) (i : Fin 2) : Bilinear :=
  (![⟨row p 1 1, -row p 1 5, row p 1 3, 0⟩,
     ⟨row p 2 1, row p 2 3, -row p 2 5, 0⟩] : Fin 2 → Bilinear) i

theorem first_eq (p : Coeff21) (x y z : ℝ) :
    coord (f21 p (x, y, z)) 0 = N1 p y z - x * D1 p y z := by
  rw [f21_eq_rows]
  simp [coord, rowEval, N1, D1, numeratorPoly, denominatorPoly, Bilinear.eval, numerator,
    denominator]

theorem tail_eq (p : Coeff21) (x y z : ℝ) (i : Fin 2) :
    coord (f21 p (x, y, z)) i.succ = (xFree p i).eval y z + x * (xLinear p i).eval y z := by
  rw [f21_eq_rows]
  fin_cases i <;>
    simp [coord, rowEval, numerator, denominator, xFree, xLinear, Bilinear.eval] <;> ring

/-- Global positivity of both x-elimination factors follows from the two
nonzero groups of the first row. This includes all normalized systems. -/
theorem positive_N1_D1 (p : Coeff21) (hp : 0 < positiveSum p unitState 0)
    (hn : 0 < negativeSum p unitState 0) {y z : ℝ} (hy : 0 < y) (hz : 0 < z) :
    0 < N1 p y z ∧ 0 < D1 p y z := by
  have hu : Positive (1, y, z) := ⟨zero_lt_one, hy, hz⟩
  have hunit : Positive unitState := ⟨zero_lt_one, zero_lt_one, zero_lt_one⟩
  have hpos := (groupSum_pos_iff p hu 0 false).mpr ((groupSum_pos_iff p hunit 0 false).mp hp)
  have hneg := (groupSum_pos_iff p hu 0 true).mpr ((groupSum_pos_iff p hunit 0 true).mp hn)
  constructor
  · simpa [groupSum, Fin.sum_univ_succ, consumes, present, reactantComplex, monomial,
      N1, numeratorPoly, Bilinear.eval, row, rowReactant, mul_assoc, add_assoc] using hpos
  · simpa [groupSum, Fin.sum_univ_succ, consumes, present, reactantComplex, monomial,
      D1, denominatorPoly, Bilinear.eval, row, rowReactant, add_assoc] using hneg

theorem norm15_positive_N1_D1 (q : Norm15) {y z : ℝ} (hy : 0 < y) (hz : 0 < z) :
    0 < N1 q.toCoeff21 y z ∧ 0 < D1 q.toCoeff21 y z :=
  positive_N1_D1 q.toCoeff21 (by rw [q.pos_one]; exact zero_lt_one)
    (by rw [q.neg_one]; exact zero_lt_one) hy hz

/-- The two cleared equations, written as polynomials on all of ℝ². -/
def cleared (p : Coeff21) (y z : ℝ) (i : Fin 2) : ℝ :=
  D1 p y z * (xFree p i).eval y z + N1 p y z * (xLinear p i).eval y z

def F2 (p : Coeff21) (y z : ℝ) : ℝ := cleared p y z 0

def F3 (p : Coeff21) (y z : ℝ) : ℝ := cleared p y z 1

theorem cleared_eq (p : Coeff21) (x y z : ℝ) (hx : N1 p y z = x * D1 p y z) (i : Fin 2) :
    cleared p y z i = D1 p y z * coord (f21 p (x, y, z)) i.succ := by
  rw [tail_eq, cleared, hx]
  ring

theorem cleared_eq_subst (p : Coeff21) (y z : ℝ) (hD : D1 p y z ≠ 0) (i : Fin 2) :
    cleared p y z i = D1 p y z * coord (f21 p (solveX p y z, y, z)) i.succ :=
  cleared_eq p _ y z ((div_mul_cancel₀ _ hD).symm) i

def IsPositiveZero (p : Coeff21) (v : ℝ × ℝ) : Prop :=
  0 < v.1 ∧ 0 < v.2 ∧ F2 p v.1 v.2 = 0 ∧ F3 p v.1 v.2 = 0

theorem x_elimination_iff (p : Coeff21) {x y z : ℝ} (hy : 0 < y) (hz : 0 < z)
    (hN : 0 < N1 p y z) (hD : 0 < D1 p y z) :
    IsPosSS21 p (x, y, z) ↔ x = solveX p y z ∧ F2 p y z = 0 ∧ F3 p y z = 0 := by
  constructor
  · rintro ⟨_, hss⟩
    have hfirst := first_eq p x y z
    rw [hss] at hfirst
    have hx : N1 p y z = x * D1 p y z := sub_eq_zero.mp hfirst.symm
    refine ⟨(eq_div_iff hD.ne').mpr hx.symm, ?_, ?_⟩
    · rw [F2, cleared_eq p x y z hx, hss]
      exact mul_zero _
    · rw [F3, cleared_eq p x y z hx, hss]
      exact mul_zero _
  · rintro ⟨rfl, h2, h3⟩
    have hx : N1 p y z = solveX p y z * D1 p y z := (div_mul_cancel₀ _ hD.ne').symm
    refine ⟨⟨div_pos hN hD, hy, hz⟩, state_ext ?_⟩
    intro i
    fin_cases i
    · change coord (f21 p (solveX p y z, y, z)) 0 = 0
      rw [first_eq, ← hx, sub_self]
    · rw [F2, cleared_eq_subst p y z hD.ne' (0 : Fin 2)] at h2
      exact (mul_eq_zero.mp h2).resolve_left hD.ne'
    · rw [F3, cleared_eq_subst p y z hD.ne' (1 : Fin 2)] at h3
      exact (mul_eq_zero.mp h3).resolve_left hD.ne'

/-- Projection onto (y,z) and rational reconstruction are inverse on the
positive steady states and the positive zeros of the cleared equations. -/
theorem global_x_elimination_of_sums (p : Coeff21) (hp : 0 < positiveSum p unitState 0)
    (hn : 0 < negativeSum p unitState 0) :
    ∃ e : {u // IsPosSS21 p u} ≃ {v // IsPositiveZero p v},
      (∀ u, (e u).val = (u.val.2.1, u.val.2.2)) ∧
      (∀ v, (e.symm v).val = (solveX p v.val.1 v.val.2, v.val.1, v.val.2)) := by
  have solve {x y z : ℝ} (hy : 0 < y) (hz : 0 < z) := by
    obtain ⟨hN, hD⟩ := positive_N1_D1 p hp hn hy hz
    exact x_elimination_iff p (x := x) hy hz hN hD
  refine ⟨{
    toFun := fun u =>
      ⟨u.val.2, u.property.1.2.1, u.property.1.2.2,
        ((solve u.property.1.2.1 u.property.1.2.2).mp u.property).2⟩
    invFun := fun v =>
      ⟨(solveX p v.val.1 v.val.2, v.val),
        (solve v.property.1 v.property.2.1).mpr ⟨rfl, v.property.2.2⟩⟩
    left_inv := fun u => Subtype.ext (Prod.ext
      ((solve u.property.1.2.1 u.property.1.2.2).mp u.property).1.symm rfl)
    right_inv := fun _ => rfl }, fun _ => rfl, fun _ => rfl⟩

theorem global_x_elimination (q : Norm15) :
    ∃ e : {u // IsPosSS21 q.toCoeff21 u} ≃ {v // IsPositiveZero q.toCoeff21 v},
      (∀ u, (e u).val = (u.val.2.1, u.val.2.2)) ∧
      (∀ v, (e.symm v).val = (solveX q.toCoeff21 v.val.1 v.val.2, v.val.1, v.val.2)) :=
  global_x_elimination_of_sums q.toCoeff21 (by rw [q.pos_one]; exact zero_lt_one)
    (by rw [q.neg_one]; exact zero_lt_one)

/-- Polynomial Jacobian of `(F2,F3)` in the columns y and z. -/
def J_F (p : Coeff21) (y z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j =>
    (denominatorPoly p).partial y z j * (xFree p i).eval y z +
      D1 p y z * (xFree p i).partial y z j +
      (numeratorPoly p).partial y z j * (xLinear p i).eval y z +
      N1 p y z * (xLinear p i).partial y z j

noncomputable def detJ_F (p : Coeff21) (y z : ℝ) : ℝ := (J_F p y z).det

theorem J_F_hasDerivAt (p : Coeff21) (y z : ℝ) (i j : Fin 2) :
    HasDerivAt (fun t => cleared p (planeSlice y z j t).1 (planeSlice y z j t).2 i)
      (J_F p y z i j) (planeCoord y z j) := by
  have hs : planeSlice y z j (planeCoord y z j) = (y, z) := by fin_cases j <;> rfl
  simpa only [cleared, J_F, D1, N1, hs, add_assoc] using
    (((denominatorPoly p).hasDerivAt y z j).fun_mul ((xFree p i).hasDerivAt y z j)).fun_add
      (((numeratorPoly p).hasDerivAt y z j).fun_mul ((xLinear p i).hasDerivAt y z j))

private theorem first_partial_x (p : Coeff21) (x y z : ℝ) :
    J21 p (x, y, z) 0 0 = -D1 p y z := by
  simp [J21, Fin.sum_univ_succ, signed, consumes, present, reactantComplex, dMonomial,
    D1, denominatorPoly, Bilinear.eval, row, rowReactant]
  ring

private theorem first_partial_tail (p : Coeff21) (x y z : ℝ) (j : Fin 2) :
    J21 p (x, y, z) 0 j.succ =
      (numeratorPoly p).partial y z j - x * (denominatorPoly p).partial y z j := by
  fin_cases j <;>
    simp [J21, Fin.sum_univ_succ, signed, consumes, present, reactantComplex, dMonomial,
      numeratorPoly, denominatorPoly, Bilinear.partial, row, rowReactant] <;> ring

private theorem tail_partial_x (p : Coeff21) (x y z : ℝ) (i : Fin 2) :
    J21 p (x, y, z) i.succ 0 = (xLinear p i).eval y z := by
  fin_cases i <;>
    simp [J21, Fin.sum_univ_succ, signed, consumes, present, reactantComplex, dMonomial,
      xLinear, Bilinear.eval, row, rowReactant] <;> ring

private theorem tail_partial_tail (p : Coeff21) (x y z : ℝ) (i j : Fin 2) :
    J21 p (x, y, z) i.succ j.succ =
      (xFree p i).partial y z j + x * (xLinear p i).partial y z j := by
  fin_cases i <;> fin_cases j <;>
    simp [J21, Fin.sum_univ_succ, signed, consumes, present, reactantComplex, dMonomial,
      xFree, xLinear, Bilinear.partial, row, rowReactant] <;> ring

private theorem schur_entries (p : Coeff21) (x y z : ℝ) (hx : N1 p y z = x * D1 p y z)
    (htail : ∀ i : Fin 2, coord (f21 p (x, y, z)) i.succ = 0) (i j : Fin 2) :
    J_F p y z i j = D1 p y z * J21 p (x, y, z) i.succ j.succ +
      J21 p (x, y, z) i.succ 0 * J21 p (x, y, z) 0 j.succ := by
  have ht := htail i
  rw [tail_eq] at ht
  have hc : (xFree p i).eval y z = -(x * (xLinear p i).eval y z) := eq_neg_of_add_eq_zero_left ht
  rw [J_F, first_partial_tail, tail_partial_x, tail_partial_tail, hx, hc]
  ring

private theorem schur_det (A : Matrix Species Species ℝ) (K : Matrix (Fin 2) (Fin 2) ℝ)
    (d : ℝ) (ha : A 0 0 = -d)
    (hk : ∀ i j : Fin 2, K i j = d * A i.succ j.succ + A i.succ 0 * A 0 j.succ) :
    K.det = -d * A.det := by
  have h0 : (0 : Fin 2).succ = (1 : Species) := rfl
  have h1 : (1 : Fin 2).succ = (2 : Species) := rfl
  simp only [Matrix.det_fin_two, Matrix.det_fin_three, hk, h0, h1, ha]
  ring

/-- The exact Schur-complement identity at a zero of the cleared system. -/
theorem schur_jacobian (p : Coeff21) (x y z : ℝ) (hD : D1 p y z ≠ 0)
    (hx : x = solveX p y z) (h2 : F2 p y z = 0) (h3 : F3 p y z = 0) :
    detJ21 p (x, y, z) = -(detJ_F p y z) / D1 p y z := by
  have hN : N1 p y z = x * D1 p y z := ((eq_div_iff hD).mp hx).symm
  have htail (i : Fin 2) : coord (f21 p (x, y, z)) i.succ = 0 := by
    have hc : cleared p y z i = 0 := by
      fin_cases i
      · exact h2
      · exact h3
    rw [cleared_eq p x y z hN] at hc
    exact (mul_eq_zero.mp hc).resolve_left hD
  have hdet := schur_det (J21 p (x, y, z)) (J_F p y z) (D1 p y z)
    (first_partial_x p x y z) (schur_entries p x y z hN htail)
  apply (eq_div_iff hD).mpr
  change (J21 p (x, y, z)).det * D1 p y z = -(J_F p y z).det
  rw [hdet]
  ring

theorem elimination_preserves_nondegeneracy (p : Coeff21) (x y z : ℝ) (hD : D1 p y z ≠ 0)
    (hx : x = solveX p y z) (h2 : F2 p y z = 0) (h3 : F3 p y z = 0) :
    detJ21 p (x, y, z) ≠ 0 ↔ detJ_F p y z ≠ 0 := by
  rw [schur_jacobian p x y z hD hx h2 h3]
  simp [div_eq_zero_iff, hD]

theorem nondegenerate_x_elimination_iff (q : Norm15) (x y z : ℝ) :
    IsNondegeneratePosSS21 q.toCoeff21 (x, y, z) ↔
      x = solveX q.toCoeff21 y z ∧ IsPositiveZero q.toCoeff21 (y, z) ∧
        detJ_F q.toCoeff21 y z ≠ 0 := by
  constructor
  · rintro ⟨hss, hdet⟩
    obtain ⟨hy, hz⟩ := hss.1.2
    obtain ⟨hN, hD⟩ := norm15_positive_N1_D1 q hy hz
    obtain ⟨hx, h2, h3⟩ := (x_elimination_iff q.toCoeff21 hy hz hN hD).mp hss
    exact ⟨hx, ⟨hy, hz, h2, h3⟩,
      (elimination_preserves_nondegeneracy q.toCoeff21 x y z hD.ne' hx h2 h3).mp hdet⟩
  · rintro ⟨hx, ⟨hy, hz, h2, h3⟩, hdet⟩
    obtain ⟨hN, hD⟩ := norm15_positive_N1_D1 q hy hz
    exact ⟨(x_elimination_iff q.toCoeff21 hy hz hN hD).mpr ⟨hx, h2, h3⟩,
      (elimination_preserves_nondegeneracy q.toCoeff21 x y z hD.ne' hx h2 h3).mpr hdet⟩

end Elimination

end ZeroOneCRNT
