module

public import ZeroOneCRNT.ExclusionCertificates
public import ZeroOneCRNT.MonomialCertificates
public import ZeroOneCRNT.PositiveRateScaling
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

set_option linter.style.header false

/-!
# An archived six-reaction certificate with the empty source omitted

In `search/m7_u42_four/m6_s6_certs.json`, the row is keyed by omitted source
mask 0 and product masks [0, 4, 0, 6, 0, 1]. The free rates p and q are on AC
and BC. The signed tests use the x-projection, with the common power of x
removed and the leading coefficient oriented positively, as in manuscript §5.4
and `EXCLUSION_GUIDE.md`.

The x-projection excludes four distinct positive steady states of the normalized
field. Positive rate scaling then transfers this exclusion to arbitrary positive
physical rates on the same reactions.
-/

@[expose] public section

namespace ZeroOneCRNT.SixReactionCertificate

open scoped BigOperators Matrix
open MonomialCertificates Polynomial

/-- In archive source order: A → ∅, B → C, AB → ∅, C → BC, AC → ∅, BC → A. -/
def reaction : Fin 6 → StdReaction :=
  ![⟨(1, 0), by decide⟩, ⟨(2, 3), by decide⟩, ⟨(4, 0), by decide⟩,
    ⟨(3, 6), by decide⟩, ⟨(5, 0), by decide⟩, ⟨(6, 1), by decide⟩]

noncomputable def rates (p q : ℝ) : StdReaction → ℝ :=
  liftRates reaction (![1, 1, 1, 1, p, q] : Fin 6 → ℝ)

theorem field (p q x y z : ℝ) :
    f (rates p q) (x, y, z) =
      (-x - x * y - p * x * z + q * y * z,
       -y - x * y + z - q * y * z,
       y - p * x * z - q * y * z) := by
  apply state_ext
  intro i
  simp only [f, coord_fromCoords, rates, mul_assoc, sum_liftRates]
  fin_cases i <;>
    norm_num [Fin.sum_univ_succ, reaction, net, stoich, present, reactantComplex,
      monomial, coord] <;> ring

/-- Coefficient matrix at x = t, with columns for 1, y, z, yz. -/
def xMatrix (p q t : ℝ) : Matrix Species (Fin 4) ℝ :=
  !![-t, -t, -(p * t), q;
     0, -1 - t, 1, -q;
     0, 1, -(p * t), -q]

theorem xMatrix_mulVec (p q t y z : ℝ) :
    xMatrix p q t *ᵥ ![1, y, z, y * z] = coord (f (rates p q) (t, y, z)) := by
  rw [field]
  funext i
  fin_cases i <;>
    norm_num [xMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, coord] <;> ring

/-- The coefficients in ascending degree after removing the factor t. -/
def xCoeffs (p q : ℝ) : Fin 5 → ℝ :=
  ![q, -q * (4 * p + 2 * q + 1), q * (3 * p ^ 2 - 2 * p * q - 3 * p - q),
    p * q * (6 * p - q + 1), 3 * p ^ 2 * q]

noncomputable def xQuartic (p q : ℝ) : ℝ[X] :=
  ∑ i : Fin 5, C (xCoeffs p q i) * X ^ i.val

/-- The unstripped signed-minor eliminant is t times the archived quartic. -/
theorem xEliminant_eq (p q t : ℝ) :
    segreEliminant (xMatrix p q t) = t * (xQuartic p q).eval t := by
  rw [xQuartic, eval_finsetSum]
  norm_num [Fin.sum_univ_succ, xCoeffs, xMatrix, segreEliminant, segreSignedMinors,
    Matrix.det_fin_three, Matrix.submatrix_apply]
  ring

private theorem xQuartic_coeff (p q : ℝ) (i : Fin 5) :
    (xQuartic p q).coeff i.val = xCoeffs p q i := by
  rw [xQuartic, finsetSum_coeff, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have hval : j.val ≠ i.val := fun h => hji (Fin.ext h)
    simp [Ne.symm hval]
  · simp

theorem xQuartic_constant (p q : ℝ) : (xQuartic p q).coeff 0 = q := by
  exact xQuartic_coeff p q 0

theorem xQuartic_coeff_four (p q : ℝ) : (xQuartic p q).coeff 4 = 3 * p ^ 2 * q := by
  exact xQuartic_coeff p q 4

theorem xQuartic_degree {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    (xQuartic p q).natDegree = 4 := by
  have hlead : 0 < (xQuartic p q).coeff 4 := by
    rw [xQuartic_coeff_four]
    positivity
  apply le_antisymm _ (le_natDegree_of_ne_zero hlead.ne')
  unfold xQuartic
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ i.isLt)

theorem xQuartic_leadingCoeff_pos {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    0 < (xQuartic p q).leadingCoeff := by
  rw [leadingCoeff, xQuartic_degree hp hq, xQuartic_coeff_four]
  positivity

/-- Indices 0 and 1 denote `0:coefficient:2` and `0:coefficient:3`, respectively. -/
def archiveTest (i : Fin 2) : SignTest 2 :=
  ![⟨[(![2, 0], 3), (![1, 1], -2), (![1, 0], -3), (![0, 1], -1)], true⟩,
    ⟨[(![1, 0], -6), (![0, 1], 1), (![0, 0], -1)], true⟩] i

def archiveRows : List (Summand 2 (Fin 2)) :=
  [⟨0, ![0, 0], 2⟩, ⟨1, ![1, 0], 1⟩]

set_option maxRecDepth 4096 in
theorem archived_check : check archiveTest archiveRows = true := by
  decide +kernel

theorem archiveTest_eval (i : Fin 2) (p q : ℝ) :
    MonomialCertificates.eval ![p, q] (archiveTest i).polynomial =
      ![3 * p ^ 2 - 2 * p * q - 3 * p - q, -6 * p + q - 1] i := by
  fin_cases i <;>
    norm_num [MonomialCertificates.eval, archiveTest, monomialValue, Fin.prod_univ_succ] <;> ring

/-- The trim factors q and pq are strictly positive on the archived domain.
Degree three has a minus sign because the oriented quartic starts with a
positive leading coefficient. -/
theorem signed_coefficients_eq_tests (p q : ℝ) :
    (xQuartic p q).coeff 2 = q * MonomialCertificates.eval ![p, q] (archiveTest 0).polynomial ∧
      -(xQuartic p q).coeff 3 =
        p * q * MonomialCertificates.eval ![p, q] (archiveTest 1).polynomial := by
  constructor
  · change (xQuartic p q).coeff (2 : Fin 5).val = _
    rw [xQuartic_coeff, archiveTest_eval]
    rfl
  · change -(xQuartic p q).coeff (3 : Fin 5).val = _
    rw [xQuartic_coeff, archiveTest_eval]
    norm_num [xCoeffs]
    ring

theorem archived_weighted_sum (p q : ℝ) :
    2 * MonomialCertificates.eval ![p, q] (archiveTest 0).polynomial +
      p * MonomialCertificates.eval ![p, q] (archiveTest 1).polynomial =
        -3 * p * q - 7 * p - 2 * q := by
  rw [archiveTest_eval, archiveTest_eval]
  norm_num
  ring

/-- The two necessary strict coefficient signs cannot hold simultaneously. -/
theorem no_alternating_signs {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    ¬ (0 < (xQuartic p q).coeff 2 ∧ 0 < -(xQuartic p q).coeff 3) := by
  rintro ⟨h₂, h₃⟩
  obtain ⟨hcoeff₂, hcoeff₃⟩ := signed_coefficients_eq_tests p q
  rw [hcoeff₂] at h₂
  rw [hcoeff₃] at h₃
  have hpos (i : Fin 2) : 0 < (![p, q] : Fin 2 → ℝ) i := by
    fin_cases i
    · exact hp
    · exact hq
  have htest (i : Fin 2) : (archiveTest i).Holds ![p, q] := by
    fin_cases i
    · exact (mul_pos_iff_of_pos_left hq).mp h₂
    · exact (mul_pos_iff_of_pos_left (mul_pos hp hq)).mp h₃
  exact check_sound archived_check hpos (fun row _ => htest row.name)

private def fiberDenominator (p x : ℝ) : ℝ :=
  (1 - x) * (1 + p * x) - 2 * p * x * (x + 2)

private theorem fiber_coordinates {p q x y z : ℝ}
    (hf : f (rates p q) (x, y, z) = (0, 0, 0)) :
    fiberDenominator p x * y = (1 + p * x) * x ∧
      fiberDenominator p x * z = (x + 2) * x := by
  rw [field, Prod.mk.injEq, Prod.mk.injEq] at hf
  obtain ⟨h₁, h₂, h₃⟩ := hf
  have hsum : -x + (1 - x) * y - 2 * p * x * z = 0 := by
    linear_combination h₁ + h₃
  have hdiff : -(x + 2) * y + (1 + p * x) * z = 0 := by
    linear_combination h₂ - h₃
  unfold fiberDenominator
  constructor
  · linear_combination (1 + p * x) * hsum + 2 * p * x * hdiff
  · linear_combination (x + 2) * hsum + (1 - x) * hdiff

/-- The x coordinate determines the full positive equilibrium. -/
theorem x_projection_injOn {p q : ℝ} (hp : 0 < p) :
    Set.InjOn Prod.fst {s : State | Positive s ∧ f (rates p q) s = (0, 0, 0)} := by
  intro ⟨x, y, z⟩ hu ⟨x', y', z'⟩ hv heq
  change x = x' at heq
  subst x'
  obtain ⟨hpos, hf⟩ := hu
  obtain ⟨_, hf'⟩ := hv
  obtain ⟨hy, hz⟩ := fiber_coordinates hf
  obtain ⟨hy', hz'⟩ := fiber_coordinates hf'
  have hx : 0 < x := hpos.1
  have hd : fiberDenominator p x ≠ 0 := by
    intro hd
    have hnonzero : 0 < (1 + p * x) * x := by positivity
    exact hnonzero.ne' (by simpa [hd] using hy.symm)
  exact Prod.ext rfl (Prod.ext (mul_left_cancel₀ hd (hy.trans hy'.symm))
    (mul_left_cancel₀ hd (hz.trans hz'.symm)))

/-- At a positive steady state, the third equation after clearing the two
reconstructed coordinates forces the deflated quartic to vanish. -/
theorem xQuartic_eval_eq_zero_of_ss {p q : ℝ} {s : State} (hpos : Positive s)
    (hf : f (rates p q) s = (0, 0, 0)) : (xQuartic p q).eval s.1 = 0 := by
  rcases s with ⟨x, y, z⟩
  obtain ⟨hy, hz⟩ := fiber_coordinates hf
  have h₃ : y - p * x * z - q * y * z = 0 := by
    rw [field, Prod.mk.injEq, Prod.mk.injEq] at hf
    exact hf.2.2
  let d := fiberDenominator p x
  let residual := d * (1 + p * x - p * x * (x + 2)) - q * (1 + p * x) * (x + 2) * x
  have hclear : x * residual = 0 := by
    calc
      x * residual = d * ((1 + p * x) * x - p * x * ((x + 2) * x)) -
          q * ((1 + p * x) * x) * ((x + 2) * x) := by
            dsimp only [residual]
            ring
      _ = d ^ 2 * (y - p * x * z - q * y * z) := by
        change d * y = (1 + p * x) * x at hy
        change d * z = (x + 2) * x at hz
        rw [← hy, ← hz]
        ring
      _ = 0 := by rw [h₃, mul_zero]
  have hQ : (xQuartic p q).eval x = q * residual := by
    rw [xQuartic, eval_finsetSum]
    norm_num [Fin.sum_univ_succ, xCoeffs, residual, d, fiberDenominator]
    ring
  rw [hQ, (mul_eq_zero.mp hclear).resolve_left hpos.1.ne', mul_zero]

/-- The normalized archived row has fewer than four distinct positive steady states. -/
theorem no_four_positive_steady_states {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    ¬ ∃ s : Fin 4 → State, Function.Injective s ∧
      ∀ i, Positive (s i) ∧ f (rates p q) (s i) = (0, 0, 0) := by
  rintro ⟨s, hinj, hss⟩
  let x (i : Fin 4) := (s i).1
  have hx : Function.Injective x := fun i j h =>
    hinj (x_projection_injOn hp (hss i) (hss j) h)
  let roots := Finset.univ.map (⟨x, hx⟩ : Fin 4 ↪ ℝ)
  let Q := xQuartic p q
  have hdegree : Q.natDegree = 4 := xQuartic_degree hp hq
  have hlead : 0 < Q.leadingCoeff := xQuartic_leadingCoeff_pos hp hq
  have hroots : ∀ t ∈ roots, Q.eval t = 0 := by
    intro t ht
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp ht
    exact xQuartic_eval_eq_zero_of_ss (hss i).1 (hss i).2
  have hsize : roots.card = 4 := by simp [roots]
  have hall := Q.roots_eq_of_natDegree_le_card_of_ne_zero hroots
    (by rw [hdegree, hsize]) (leadingCoeff_ne_zero.mp hlead.ne')
  have hcard : Q.roots.card = Q.natDegree := by rw [hall, hdegree, ← hsize]; rfl
  have he (k : ℕ) (hk : k ≤ 4) : 0 < Q.roots.esymm k := by
    rw [hall]
    change 0 < ((Finset.univ : Finset (Fin 4)).val.map x).esymm k
    rw [Finset.esymm_map_val]
    exact Finset.sum_pos (fun u _ => Finset.prod_pos (fun i _ => (hss i).1.1))
      (Finset.powersetCard_nonempty.mpr (by simpa using hk))
  have h₂ := coeff_eq_esymm_roots_of_card hcard (k := 2) (by omega)
  have h₃ := coeff_eq_esymm_roots_of_card hcard (k := 3) (by omega)
  rw [hdegree] at h₂ h₃
  norm_num at h₂ h₃
  apply no_alternating_signs hp hq
  change 0 < Q.coeff 2 ∧ 0 < -Q.coeff 3
  rw [h₂, h₃]
  exact ⟨mul_pos hlead (he 2 (by decide)), by
    nlinarith only [mul_pos hlead (he 1 (by decide))]⟩

/-- Archive order is A, B, AB, C, AC, BC. This divisor makes the AB rate one
after all three singleton rates are set to one. -/
noncomputable def physicalRateDivisor (κ : Fin 6 → ℝ) : ℝ :=
  κ 0 * κ 1 / κ 2

noncomputable def physicalConcentrationScale (κ : Fin 6 → ℝ) : State :=
  let σ := physicalRateDivisor κ
  (σ / κ 0, σ / κ 1, σ / κ 3)

theorem physicalRateDivisor_pos {κ : Fin 6 → ℝ} (hκ : ∀ i, 0 < κ i) :
    0 < physicalRateDivisor κ :=
  div_pos (mul_pos (hκ 0) (hκ 1)) (hκ 2)

theorem physicalConcentrationScale_pos {κ : Fin 6 → ℝ} (hκ : ∀ i, 0 < κ i) :
    Positive (physicalConcentrationScale κ) :=
  let hσ := physicalRateDivisor_pos hκ
  ⟨div_pos hσ (hκ 0), div_pos hσ (hκ 1), div_pos hσ (hκ 3)⟩

/-- The free normalized rates on AC and BC, respectively. -/
noncomputable def normalizedACRate (κ : Fin 6 → ℝ) : ℝ :=
  κ 4 * κ 1 / (κ 2 * κ 3)

noncomputable def normalizedBCRate (κ : Fin 6 → ℝ) : ℝ :=
  κ 5 * κ 0 / (κ 2 * κ 3)

theorem normalizedPairRates_pos {κ : Fin 6 → ℝ} (hκ : ∀ i, 0 < κ i) :
    0 < normalizedACRate κ ∧ 0 < normalizedBCRate κ :=
  ⟨div_pos (mul_pos (hκ 4) (hκ 1)) (mul_pos (hκ 2) (hκ 3)),
    div_pos (mul_pos (hκ 5) (hκ 0)) (mul_pos (hκ 2) (hκ 3))⟩

theorem scaled_physical_rates {κ : Fin 6 → ℝ} (hκ : ∀ i, 0 < κ i) :
    PositiveRateScaling.scaleRates reaction κ (physicalConcentrationScale κ)
        (physicalRateDivisor κ) =
      ![1, 1, 1, 1, normalizedACRate κ, normalizedBCRate κ] := by
  funext i
  fin_cases i <;>
    norm_num [PositiveRateScaling.scaleRates, reaction, monomial, physicalConcentrationScale,
      physicalRateDivisor, normalizedACRate, normalizedBCRate] <;>
    field_simp [(hκ 0).ne', (hκ 1).ne', (hκ 2).ne', (hκ 3).ne']

/-- Fewer than four distinct positive steady states for every positive physical
rate assignment to the six archived reactions. -/
theorem no_four_positive_steady_states_physical {κ : Fin 6 → ℝ} (hκ : ∀ i, 0 < κ i) :
    ¬ ∃ s : Fin 4 → State, Function.Injective s ∧
      ∀ i, Positive (s i) ∧ f (liftRates reaction κ) (s i) = (0, 0, 0) := by
  rintro ⟨s, hinj, hss⟩
  let e := (PositiveRateScaling.steadyStateEquiv reaction κ
    (physicalConcentrationScale_pos hκ) (physicalRateDivisor_pos hκ)).symm
  let t (i : Fin 4) := e ⟨s i, hss i⟩
  obtain ⟨hp, hq⟩ := normalizedPairRates_pos hκ
  apply no_four_positive_steady_states hp hq
  refine ⟨fun i => (t i).val, ?_, ?_⟩
  · intro i j h
    exact hinj (congrArg Subtype.val (e.injective (Subtype.ext h)))
  · intro i
    have hnormalized :
        liftRates reaction (PositiveRateScaling.scaleRates reaction κ
          (physicalConcentrationScale κ) (physicalRateDivisor κ)) =
          rates (normalizedACRate κ) (normalizedBCRate κ) := by
      simpa only [rates] using congrArg (liftRates reaction) (scaled_physical_rates hκ)
    exact ⟨(t i).property.1,
      (congrArg (fun k => f k (t i).val) hnormalized.symm).trans (t i).property.2⟩

end ZeroOneCRNT.SixReactionCertificate
