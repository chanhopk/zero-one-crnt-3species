module

public import ZeroOneCRNT.MinimalWitnesses

set_option linter.style.header false

/-! The five-reaction, five-source witness in manuscript Table 5. -/

@[expose] public section

namespace ZeroOneCRNT

/-- ∅ → B, A → AC, AB → ∅, AC → AB, BC → A, in Table 5 order. -/
def fiveSourceReaction : Fin 5 → StdReaction :=
  ![⟨(0, 2), by decide⟩, ⟨(1, 5), by decide⟩, ⟨(4, 0), by decide⟩,
    ⟨(5, 4), by decide⟩, ⟨(6, 1), by decide⟩]

def fiveSourceRateList : Fin 5 → ℕ := ![1, 2, 1, 1, 1]

noncomputable def fiveSourceRates : StdReaction → ℝ :=
  liftRates fiveSourceReaction (fun i => (fiveSourceRateList i : ℝ))

theorem fiveSourceRates_support : Function.support fiveSourceRates = Set.range fiveSourceReaction :=
  liftRates_support fiveSourceReaction _ (by decide) (by
    intro i
    fin_cases i <;> norm_num [fiveSourceRateList])

theorem fiveSourceReaction_restricted_distinct_sources :
    (∀ i, molecularity (fiveSourceReaction i).val.2 ≤ 2) ∧
      Function.Injective (fun i => (fiveSourceReaction i).val.1) := by
  decide

theorem fiveSource_f (x y z : ℝ) :
    f fiveSourceRates (x, y, z) =
      (y * z - x * y, 1 - x * y + x * z - y * z, 2 * x - x * z - y * z) := by
  apply state_ext
  intro i
  simp only [f, coord_fromCoords, fiveSourceRates, mul_assoc, sum_liftRates]
  fin_cases i <;>
    norm_num [Fin.sum_univ_succ, fiveSourceReaction, fiveSourceRateList, net, stoich, present,
      reactantComplex, monomial, coord] <;> ring

theorem fiveSource_J (x y z : ℝ) :
    J_f fiveSourceRates (x, y, z) =
      !![-y, z - x, y; z - y, -x - z, x - y; 2 - z, -z, -x - y] := by
  ext i j
  simp only [J_f, fiveSourceRates, mul_assoc, sum_liftRates]
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.sum_univ_succ, fiveSourceReaction, fiveSourceRateList, net, stoich, present,
      reactantComplex, dMonomial, coord, Matrix.of_apply] <;> ring

/-- Every positive equilibrium of the five-source witness is one of the two
explicit rational points, without assuming nondegeneracy. -/
theorem fiveSource_positive_equilibria (u : State) :
    (Positive u ∧ f fiveSourceRates u = (0, 0, 0)) ↔
      u = (1, 1, 1) ∨ u = (1 / 3, 5 / 3, 1 / 3) := by
  constructor
  · rcases u with ⟨x, y, z⟩
    rintro ⟨⟨hx, hy, _⟩, hf⟩
    rw [fiveSource_f, Prod.mk.injEq, Prod.mk.injEq] at hf
    obtain ⟨h1, h2, h3⟩ := hf
    have hz : z = x := by
      have hm : y * (z - x) = 0 := by linarith only [h1, mul_sub y z x, mul_comm x y]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left hy.ne')
    subst z
    have hyx : y = 2 - x := by
      have hm : x * (2 - x - y) = 0 := by nlinarith only [h3]
      have h := (mul_eq_zero.mp hm).resolve_left hx.ne'
      linarith
    subst y
    have hfactor : (x - 1) * (3 * x - 1) = 0 := by nlinarith only [h2]
    rcases mul_eq_zero.mp hfactor with h | h
    · have hval : x = 1 := by linarith
      subst x
      norm_num
    · have hval : x = 1 / 3 := by linarith
      subst x
      norm_num
  · rintro (rfl | rfl) <;> norm_num [Positive, fiveSource_f]

theorem fiveSource_det_values :
    detJ_f fiveSourceRates (1, 1, 1) = -2 ∧
      detJ_f fiveSourceRates (1 / 3, 5 / 3, 1 / 3) = 10 / 9 := by
  simp only [detJ_f, fiveSource_J, Matrix.det_fin_three]
  norm_num

theorem fiveSource_unit_routhHurwitz : RouthHurwitzStable (J_f fiveSourceRates (1, 1, 1)) := by
  rw [fiveSource_J]
  norm_num [RouthHurwitzStable, rhA1, rhA2, rhA3, principalMinors₂, Matrix.trace,
    Matrix.det_fin_three, Fin.sum_univ_succ]

end ZeroOneCRNT
