module

public import ZeroOneCRNT.MinimalWitnesses
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

set_option linter.style.header false

/-!
# Singular equilibrium between two regular equilibria of negative determinant

The reaction list and physical integer rates are the `2,2` entry of
`proofs/stability/joint_rs_witnesses.json`. The common divisor 4,000 gives the
field used for the calculations in manuscript §7.3. Equilibrium membership and
Jacobian determinant signs in the conclusion refer to the physical field.
-/

@[expose] public section

namespace ZeroOneCRNT.SingularAlternationWitness

open RatInterval

def reaction : Fin 12 → StdReaction :=
  ![⟨(0, 1), by decide⟩, ⟨(0, 3), by decide⟩, ⟨(1, 0), by decide⟩,
    ⟨(4, 6), by decide⟩, ⟨(5, 6), by decide⟩, ⟨(2, 0), by decide⟩,
    ⟨(2, 4), by decide⟩, ⟨(2, 6), by decide⟩, ⟨(6, 2), by decide⟩,
    ⟨(6, 3), by decide⟩, ⟨(3, 0), by decide⟩, ⟨(3, 5), by decide⟩]

def rateList : Fin 12 → ℝ :=
  ![3160, 840, 10000, 5, 4000, 4000, 27762, 4038, 4000, 4000, 5600, 5600]

noncomputable def rates : StdReaction → ℝ := liftRates reaction rateList

private theorem reaction_inj : Function.Injective reaction := by decide

private theorem rateList_pos (i : Fin 12) : 0 < rateList i := by
  fin_cases i <;> norm_num [rateList]

theorem rates_restricted (e : StdReaction) (he : 2 < molecularity e.val.2) :
    rates e = 0 := by
  by_contra hn
  have hs : e ∈ Function.support rates := hn
  rw [show Function.support rates = Set.range reaction from
    liftRates_support reaction rateList reaction_inj rateList_pos] at hs
  obtain ⟨i, rfl⟩ := hs
  have hproducts : ∀ i, molecularity (reaction i).val.2 ≤ 2 := by decide
  exact (not_lt_of_ge (hproducts i)) he

noncomputable def thirdComponent (x y z : ℝ) : ℝ :=
  21 / 100 + 2019 / 2000 * y + x * y / 800 - 7 / 5 * z - y * z

theorem physical_field (x y z : ℝ) :
    f rates (x, y, z) =
      (4000 * (1 + (159 / 20 - z) * y - (5 / 2 + z) * x - thirdComponent x y z),
       4000 * (z * x - (1 + z) * y),
       4000 * thirdComponent x y z) := by
  apply state_ext
  intro i
  simp only [f, coord_fromCoords, rates, mul_assoc, sum_liftRates]
  fin_cases i <;>
    norm_num [Fin.sum_univ_succ, reaction, rateList, net, stoich, present, reactantComplex,
      monomial, coord, thirdComponent] <;> ring

noncomputable def denominator (z : ℝ) : ℝ :=
  2 * z ^ 2 - 89 / 20 * z + 5 / 2

theorem denominator_pos (z : ℝ) : 0 < denominator z := by
  unfold denominator
  nlinarith only [sq_nonneg (z - 89 / 80)]

noncomputable def point (z : ℝ) : State :=
  ((1 + z) / denominator z, z / denominator z, z)

def quadratic (z : ℝ) : ℝ := 2240 * z ^ 2 - 2784 * z + 525

def quadraticSlope (z : ℝ) : ℝ := 4480 * z - 2784

theorem point_positive {z : ℝ} (hz : 0 < z) : Positive (point z) :=
  ⟨div_pos (by linarith) (denominator_pos z), div_pos hz (denominator_pos z), hz⟩

theorem point_one : point 1 = (40, 20, 1) := by
  norm_num [point, denominator]

/-- Substitution solves the second equation and makes the first and third
residuals opposite. The residual includes the physical common factor 4,000. -/
theorem physical_reconstruction (z : ℝ) :
    f rates (point z) =
      (10 * (z - 1) ^ 3 * quadratic z / denominator z ^ 2,
        0, -(10 * (z - 1) ^ 3 * quadratic z / denominator z ^ 2)) := by
  have hd := (denominator_pos z).ne'
  rw [point, physical_field]
  apply state_ext
  intro i
  fin_cases i <;> norm_num [coord, thirdComponent] <;> field_simp [hd] <;>
    simp only [denominator, quadratic] <;> ring

/-- The two linear equilibrium equations recover the unique point at a given z. -/
theorem physical_steady_state_iff (x y z : ℝ) :
    f rates (x, y, z) = (0, 0, 0) ↔
      (x, y, z) = point z ∧ (z = 1 ∨ quadratic z = 0) := by
  constructor
  · intro hf
    have h := hf
    rw [physical_field, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨h₁, h₂, h₃⟩ := h
    have hdiff : z * x - (1 + z) * y = 0 := by linarith only [h₂]
    have hsum : 1 + (159 / 20 - z) * y - (5 / 2 + z) * x = 0 := by
      linarith only [h₁, h₃]
    have hx : denominator z * x = 1 + z := by
      unfold denominator
      linear_combination -(1 + z) * hsum - (159 / 20 - z) * hdiff
    have hy : denominator z * y = z := by
      unfold denominator
      linear_combination -z * hsum - (5 / 2 + z) * hdiff
    have hd := (denominator_pos z).ne'
    have hpoint : (x, y, z) = point z := by
      rw [point]
      exact Prod.ext ((eq_div_iff hd).mpr (by simpa only [mul_comm] using hx))
        (Prod.ext ((eq_div_iff hd).mpr (by simpa only [mul_comm] using hy)) rfl)
    rw [hpoint, physical_reconstruction, Prod.mk.injEq] at hf
    have hnum := (div_eq_iff (pow_ne_zero 2 hd)).mp hf.1
    have hprod : (z - 1) ^ 3 * quadratic z = 0 := by
      have hmul : 10 * ((z - 1) ^ 3 * quadratic z) = 0 := by linear_combination hnum
      exact (mul_eq_zero.mp hmul).resolve_left (by norm_num)
    rcases mul_eq_zero.mp hprod with hpow | hq
    · exact ⟨hpoint, Or.inl (sub_eq_zero.mp ((pow_eq_zero_iff (by decide)).mp hpow))⟩
    · exact ⟨hpoint, Or.inr hq⟩
  · rintro ⟨hpoint, hz | hz⟩
    · rw [hpoint, hz, physical_reconstruction]
      norm_num
    · rw [hpoint, physical_reconstruction, hz, mul_zero, zero_div, neg_zero]

/-- The Jacobian of the field divided uniformly by 4,000. -/
noncomputable def jacobian (x y z : ℝ) : Matrix Species Species ℝ :=
  !![-5 / 2 - z - y / 800, 13881 / 2000 - x / 800, 7 / 5 - x;
     z, -1 - z, x - y;
     y / 800, 2019 / 2000 + x / 800 - z, -7 / 5 - y]

theorem physical_jacobian (x y z : ℝ) :
    J_f rates (x, y, z) = (4000 : ℝ) • jacobian x y z := by
  ext i j
  simp only [J_f, rates, mul_assoc, sum_liftRates, Matrix.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.sum_univ_succ, reaction, rateList, net, stoich, present, reactantComplex,
      dMonomial, coord, jacobian] <;> ring

private theorem det_jacobian_on_point (z : ℝ) :
    400 * denominator z ^ 2 * (jacobian (point z).1 (point z).2.1 z).det =
      (z - 1) ^ 2 * ((2 * (z - 1) * (4 * z - 89 / 20) - 3 * denominator z) * quadratic z -
        (z - 1) * denominator z * quadraticSlope z) := by
  have hd := (denominator_pos z).ne'
  norm_num [point, jacobian, Matrix.det_fin_three]
  field_simp [hd]
  simp only [denominator, quadratic, quadraticSlope]
  ring

/-- The determinant identity on the two quadratic zeros, in physical units. -/
theorem physical_det_on_quadratic {z : ℝ} (hq : quadratic z = 0) :
    400 * denominator z * detJ_f rates (point z) =
      -((4000 : ℝ) ^ 3) * ((z - 1) ^ 3 * quadraticSlope z) := by
  have h := det_jacobian_on_point z
  rw [hq, mul_zero, zero_sub] at h
  have hdet : 400 * denominator z * (jacobian (point z).1 (point z).2.1 z).det =
      -((z - 1) ^ 3 * quadraticSlope z) := by
    apply mul_left_cancel₀ (denominator_pos z).ne'
    linear_combination h
  rw [detJ_f, show point z = ((point z).1, (point z).2.1, z) from rfl,
    physical_jacobian, Matrix.det_smul]
  simp only [Fintype.card_fin]
  linear_combination (4000 : ℝ) ^ 3 * hdet

theorem physical_det_at_middle : detJ_f rates (40, 20, 1) = 0 := by
  rw [detJ_f, physical_jacobian, Matrix.det_smul]
  norm_num [jacobian, Matrix.det_fin_three]

private theorem quadratic_roots :
    ∃ a b : ℝ, (0 < a ∧ a < 1) ∧ (1 < b ∧ b < 2) ∧ quadratic a = 0 ∧ quadratic b = 0 := by
  have hc : Continuous quadratic := by unfold quadratic; fun_prop
  obtain ⟨a, ha, hqa⟩ := root_in_box quadratic hc ⟨0, 1⟩ (by norm_num)
    (by right; norm_num [quadratic])
  obtain ⟨b, hb, hqb⟩ := root_in_box quadratic hc ⟨1, 2⟩ (by norm_num)
    (by left; norm_num [quadratic])
  refine ⟨a, b, ⟨?_, ?_⟩, ⟨?_, ?_⟩, hqa, hqb⟩
  · apply lt_of_le_of_ne (by simpa using ha.1)
    intro h
    rw [← h] at hqa
    norm_num [quadratic] at hqa
  · apply lt_of_le_of_ne (by simpa using ha.2)
    intro h
    rw [h] at hqa
    norm_num [quadratic] at hqa
  · apply lt_of_le_of_ne (by simpa using hb.1)
    intro h
    rw [← h] at hqb
    norm_num [quadratic] at hqb
  · apply lt_of_le_of_ne (by simpa using hb.2)
    intro h
    rw [h] at hqb
    norm_num [quadratic] at hqb

private theorem root_pair_sum {a b : ℝ} (ha : quadratic a = 0) (hb : quadratic b = 0)
    (hab : a ≠ b) : 2240 * (a + b) = 2784 := by
  unfold quadratic at ha hb
  have h : (a - b) * (2240 * (a + b) - 2784) = 0 := by linear_combination ha - hb
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hab))

private theorem det_neg_of_quadratic_crossing {z : ℝ} (hq : quadratic z = 0)
    (hc : 0 < (z - 1) ^ 3 * quadraticSlope z) : detJ_f rates (point z) < 0 := by
  have hD : 0 < 400 * denominator z := mul_pos (by norm_num) (denominator_pos z)
  have hn : 400 * denominator z * detJ_f rates (point z) < 0 := by
    rw [physical_det_on_quadratic hq]
    exact mul_neg_of_neg_of_pos (by norm_num) hc
  rw [mul_neg_iff] at hn
  exact (hn.resolve_right (fun ht => hD.not_gt ht.1)).2

/-- Exactly three positive steady states in increasing z order. The middle
point is singular and the other two have negative physical determinant. -/
theorem exists_exact_singular_alternation_witness :
    (∀ e, 0 ≤ rates e) ∧ (∀ e, 2 < molecularity e.val.2 → rates e = 0) ∧
    Nat.card (Function.support rates) = 12 ∧
    ∃ lower upper : State, lower.2.2 < 1 ∧ 1 < upper.2.2 ∧
      (∀ v, Positive v ∧ f rates v = (0, 0, 0) ↔
        v = lower ∨ v = (40, 20, 1) ∨ v = upper) ∧
      detJ_f rates lower < 0 ∧ detJ_f rates (40, 20, 1) = 0 ∧ detJ_f rates upper < 0 := by
  obtain ⟨a, b, ha, hb, hqa, hqb⟩ := quadratic_roots
  have hab : a < b := ha.2.trans hb.1
  have hsum := root_pair_sum hqa hqb hab.ne
  have hsa : quadraticSlope a < 0 := by unfold quadraticSlope; linarith only [hsum, hab]
  have hsb : 0 < quadraticSlope b := by unfold quadraticSlope; linarith only [hsum, hab]
  have hda := det_neg_of_quadratic_crossing hqa
    (mul_pos_of_neg_of_neg ((by decide : Odd (3 : ℕ)).pow_neg (sub_neg.mpr ha.2)) hsa)
  have hdb := det_neg_of_quadratic_crossing hqb
    (mul_pos (pow_pos (sub_pos.mpr hb.1) 3) hsb)
  refine ⟨liftRates_nonneg reaction rateList rateList_pos, rates_restricted,
    liftRates_card reaction rateList reaction_inj rateList_pos,
    point a, point b, ha.2, hb.1, ?_, hda, physical_det_at_middle, hdb⟩
  intro ⟨x, y, z⟩
  constructor
  · rintro ⟨_, hf⟩
    obtain ⟨hv, hz | hqz⟩ := (physical_steady_state_iff x y z).mp hf
    · exact Or.inr (Or.inl (hv.trans ((congrArg point hz).trans point_one)))
    · by_cases hza : z = a
      · exact Or.inl (hv.trans (congrArg point hza))
      · have hzsum := root_pair_sum hqz hqa hza
        have hzb : z = b := by linarith only [hzsum, hsum]
        exact Or.inr (Or.inr (hv.trans (congrArg point hzb)))
  · rintro (hv | hv | hv) <;> rw [hv]
    · exact ⟨point_positive ha.1, by
        rw [physical_reconstruction, hqa, mul_zero, zero_div, neg_zero]⟩
    · rw [← point_one]
      exact ⟨point_positive (by norm_num), by rw [physical_reconstruction]; norm_num⟩
    · exact ⟨point_positive ((by norm_num : (0 : ℝ) < 1).trans hb.1), by
        rw [physical_reconstruction, hqb, mul_zero, zero_div, neg_zero]⟩

end ZeroOneCRNT.SingularAlternationWitness
