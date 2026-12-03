module

public import ZeroOneCRNT.MinimalWitnesses
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.ComputeDegree

set_option linter.style.header false

/-! Integer-rate witnesses in the product-restricted universe. -/

@[expose] public section

namespace ZeroOneCRNT

open RatInterval

/-- A nonzero polynomial has no further roots once a list of distinct roots
reaches its degree bound. -/
private theorem eq_root_of_natDegree_le {n : ℕ} {p : Polynomial ℝ} (hp : p ≠ 0)
    (hdegree : p.natDegree ≤ n) {r : Fin n → ℝ} (hinj : Function.Injective r)
    (hroot : ∀ i, p.eval (r i) = 0) {x : ℝ} (hx : p.eval x = 0) :
    ∃ i, x = r i := by
  let roots := Finset.univ.map (⟨r, hinj⟩ : Fin n ↪ ℝ)
  have hroots : ∀ y ∈ roots, p.eval y = 0 := by
    intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hy
    exact hroot i
  have hcard : roots.card = n := by simp [roots]
  have hall := p.roots_eq_of_natDegree_le_card_of_ne_zero hroots (hcard.symm ▸ hdegree) hp
  have hmem := (Polynomial.mem_roots hp).mpr hx
  rw [hall] at hmem
  obtain ⟨i, _, hi⟩ := Finset.mem_map.mp (Finset.mem_def.mpr hmem)
  exact ⟨i, hi.symm⟩

/-- C → A, C → AC, B → AC, B → A, B → AB, BC → ∅, BC → C,
A → ∅, AC → BC, AB → BC, ∅ → C, in certificate order. -/
def cone42Reaction (i : Fin 11) : StdReaction :=
  (![⟨(3, 1), by decide⟩, ⟨(3, 5), by decide⟩, ⟨(2, 5), by decide⟩, ⟨(2, 1), by decide⟩,
    ⟨(2, 4), by decide⟩, ⟨(6, 0), by decide⟩, ⟨(6, 3), by decide⟩, ⟨(1, 0), by decide⟩,
    ⟨(5, 6), by decide⟩, ⟨(4, 6), by decide⟩, ⟨(0, 3), by decide⟩] : Fin 11 → StdReaction) i

def cone42RateList : Fin 11 → ℕ := ![1, 107, 60, 480, 5940, 7, 56, 5832, 108, 12, 1]

noncomputable def cone42Rates : StdReaction → ℝ :=
  liftRates cone42Reaction (fun i => (cone42RateList i : ℝ))

private theorem cone42Reaction_injective : Function.Injective cone42Reaction := by decide

private theorem cone42Reaction_product (i : Fin 11) :
    molecularity (cone42Reaction i).val.2 ≤ 2 := by
  revert i
  decide

private theorem cone42RateList_pos (i : Fin 11) : 0 < (cone42RateList i : ℝ) := by
  fin_cases i <;> norm_num [cone42RateList]

theorem cone42Rates_nonneg (e : StdReaction) : 0 ≤ cone42Rates e :=
  liftRates_nonneg cone42Reaction _ cone42RateList_pos e

theorem cone42Rates_support : Function.support cone42Rates = Set.range cone42Reaction :=
  liftRates_support cone42Reaction _ cone42Reaction_injective cone42RateList_pos

theorem cone42Rates_card : Nat.card (Function.support cone42Rates) = 11 :=
  liftRates_card cone42Reaction _ cone42Reaction_injective cone42RateList_pos

theorem cone42Rates_restricted (e : StdReaction) (he : molecularity e.val.2 > 2) :
    cone42Rates e = 0 := by
  by_contra hn
  have hs : e ∈ Function.support cone42Rates := hn
  rw [cone42Rates_support] at hs
  obtain ⟨i, rfl⟩ := hs
  exact (not_lt_of_ge (cone42Reaction_product i)) he

theorem cone42Rates_nat_bound (e : StdReaction) :
    ∃ n : ℕ, n ≤ 5940 ∧ cone42Rates e = n := by
  by_cases he : e ∈ Set.range cone42Reaction
  · obtain ⟨i, rfl⟩ := he
    refine ⟨cone42RateList i, ?_, ?_⟩
    · fin_cases i <;> norm_num [cone42RateList]
    · simp [cone42Rates, liftRates, cone42Reaction_injective.eq_iff]
  · have hzero : cone42Rates e = 0 := by
      by_contra hn
      have hs : e ∈ Function.support cone42Rates := hn
      exact he (cone42Rates_support ▸ hs)
    exact ⟨0, Nat.zero_le _, by simpa only [Nat.cast_zero] using hzero⟩

theorem cone42Rates_coeff :
    ∃ p : Coeff21, InCone42 p ∧ f cone42Rates = f21 p ∧ J_f cone42Rates = J21 p := by
  obtain ⟨p, hf, hJ⟩ := sound_49_to_21 cone42Rates cone42Rates_nonneg
  have hp := (equiv_42_cone p).mp
    ⟨cone42Rates, cone42Rates_nonneg, cone42Rates_restricted, hf.symm, hJ.symm⟩
  exact ⟨p, hp, hf.symm, hJ.symm⟩

theorem cone42_f (x y z : ℝ) :
    f cone42Rates (x, y, z) =
      (108 * z + 6480 * y - (5832 + 108 * z + 12 * y) * x,
       108 * x * z - (540 + 63 * z) * y,
       1 + 60 * y + 12 * x * y - z - 7 * y * z) := by
  apply state_ext
  intro i
  simp only [f, coord_fromCoords, cone42Rates, mul_assoc, sum_liftRates]
  fin_cases i <;>
    norm_num [Fin.sum_univ_succ, cone42Reaction, cone42RateList, net, stoich, present,
      reactantComplex, monomial, coord] <;> ring

private def cone42JacExpr : Matrix Species Species (Expr Species) :=
  let c : ℚ → Expr Species := Expr.const
  let x := Expr.var 0
  let y := Expr.var 1
  let z := Expr.var 2
  !![-(c 5832 + c 108 * z + c 12 * y), c 6480 - c 12 * x, c 108 - c 108 * x;
     c 108 * z, -(c 540 + c 63 * z), c 108 * x - c 63 * y;
     c 12 * y, c 60 + c 12 * x - c 7 * z, -(c 1 + c 7 * y)]

private theorem cone42_jac_eq (u : State) :
    J_f cone42Rates u = evalJacobian cone42JacExpr u := by
  ext i j
  simp only [J_f, cone42Rates, mul_assoc, sum_liftRates, evalJacobian]
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.sum_univ_succ, cone42Reaction, cone42RateList, net, stoich, present,
      reactantComplex, dMonomial, cone42JacExpr, coord] <;> ring

/-- The determinant of the linear system from the second equation and the
sum of the first and third equations is 216 times this polynomial. -/
def cone42Denominator (z : ℝ) : ℝ := 35 * z ^ 2 - 1299 * z + 14580

theorem cone42Denominator_pos (z : ℝ) : 0 < cone42Denominator z := by
  unfold cone42Denominator
  nlinarith only [sq_nonneg (70 * z - 1299)]

noncomputable def cone42Point (z : ℝ) : State :=
  (((1 + 107 * z) * (60 + 7 * z) / 24) / cone42Denominator z,
   ((1 + 107 * z) * z / 2) / cone42Denominator z, z)

def cone42Polynomial (z : ℝ) : ℝ :=
  -57330 * z ^ 5 + 2843575 * z ^ 4 - 49004900 * z ^ 3 + 349207411 * z ^ 2 -
    1000071300 * z + 850305600

/-- The reconstructed state solves the second equation and has opposite
residuals in the first and third equations. -/
theorem cone42_reconstruction (z : ℝ) :
    f cone42Rates (cone42Point z) =
      (-(cone42Polynomial z / (4 * cone42Denominator z ^ 2)),
       0, cone42Polynomial z / (4 * cone42Denominator z ^ 2)) := by
  have hd := (cone42Denominator_pos z).ne'
  rw [cone42Point, cone42_f]
  apply state_ext
  intro i
  fin_cases i <;> simp [coord] <;> field_simp [hd] <;>
    simp only [cone42Denominator, cone42Polynomial] <;> ring

private def cone42Box (i : Fin 5) : RatInterval :=
  let lower : ℚ := ![143948772, 431657119, 715001633, 1668189870, 2001214813] i
  ⟨lower / 100000000, (lower + 1) / 100000000⟩

private theorem cone42_roots (i : Fin 5) :
    ∃ z, (cone42Box i).Contains z ∧ cone42Polynomial z = 0 := by
  have hc : Continuous cone42Polynomial := by unfold cone42Polynomial; fun_prop
  apply root_in_box _ hc
  · fin_cases i <;> norm_num [cone42Box]
  · fin_cases i <;> norm_num [cone42Box, cone42Polynomial]

private theorem cone42_boxes_ordered (i j : Fin 5) (h : i < j) :
    (cone42Box i).hi < (cone42Box j).lo := by
  revert i j
  decide +kernel

private def cone42DenExpr : Expr Unit :=
  let z := Expr.var ()
  Expr.const 35 * z * z - Expr.const 1299 * z + Expr.const 14580

private def cone42NxExpr : Expr Unit :=
  let z := Expr.var ()
  (Expr.const 1 + Expr.const 107 * z) * (Expr.const 60 + Expr.const 7 * z) * Expr.const (1 / 24)

private def cone42NyExpr : Expr Unit :=
  let z := Expr.var ()
  (Expr.const 1 + Expr.const 107 * z) * z * Expr.const (1 / 2)

private def cone42DenBox (b : RatInterval) : RatInterval :=
  Expr.bounds (fun _ => b) cone42DenExpr

private def cone42CoordBoxes (b : RatInterval) (i : Species) : RatInterval :=
  let d := cone42DenBox b
  ![divideByPositive (Expr.bounds (fun _ => b) cone42NxExpr) d,
    divideByPositive (Expr.bounds (fun _ => b) cone42NyExpr) d, b] i

private theorem cone42_coord_enclosures {b : RatInterval} {z : ℝ}
    (hz : b.Contains z) (hd : 0 < (cone42DenBox b).lo) (i : Species) :
    (cone42CoordBoxes b i).Contains (coord (cone42Point z) i) := by
  have den : Expr.eval (fun _ => z) cone42DenExpr = cone42Denominator z := by
    norm_num [cone42DenExpr, cone42Denominator, pow_two, mul_assoc]
  have nx : Expr.eval (fun _ => z) cone42NxExpr = (1 + 107 * z) * (60 + 7 * z) / 24 := by
    norm_num [cone42NxExpr, div_eq_mul_inv]
  have ny : Expr.eval (fun _ => z) cone42NyExpr = (1 + 107 * z) * z / 2 := by
    norm_num [cone42NyExpr, div_eq_mul_inv]
  have hden : (cone42DenBox b).Contains (cone42Denominator z) := by
    simpa only [cone42DenBox, den] using Expr.bounds_sound _ _ (fun _ => hz) cone42DenExpr
  have hx := Expr.bounds_sound _ _ (fun _ => hz) cone42NxExpr
  have hy := Expr.bounds_sound _ _ (fun _ => hz) cone42NyExpr
  rw [nx] at hx
  rw [ny] at hy
  fin_cases i
  · exact contains_divideByPositive hx hden hd
  · exact contains_divideByPositive hy hden hd
  · exact hz

private def cone42Stable (i : Fin 5) : Bool := decide (i.val % 2 = 0)

set_option maxRecDepth 4096 in
private theorem cone42_boxes_checked (i : Fin 5) :
    0 < (cone42DenBox (cone42Box i)).lo ∧
    (∀ j, 0 < (cone42CoordBoxes (cone42Box i) j).lo) ∧
    jacobianBoxChecks cone42JacExpr (cone42CoordBoxes (cone42Box i)) (cone42Stable i) := by
  fin_cases i <;> unfold jacobianBoxChecks <;> decide +kernel

private theorem cone42_steady_states :
    ∃ u : Fin 5 → State, Function.Injective u ∧ StrictMono (fun i => (u i).2.2) ∧
      (∀ i, IsNondegeneratePosSS cone42Rates (u i)) ∧
      (∀ i, RouthHurwitzStable (J_f cone42Rates (u i)) ↔ cone42Stable i = true) ∧
      (∀ i, if cone42Stable i then detJ_f cone42Rates (u i) < 0
        else 0 < detJ_f cone42Rates (u i)) := by
  apply exists_ordered_steady_states_from_boxes cone42Rates cone42Polynomial cone42Point
    (fun _ => rfl) cone42Box cone42Stable cone42_roots cone42_boxes_ordered
  intro i z hz hroot
  obtain ⟨hd, hp, hj⟩ := cone42_boxes_checked i
  have hcoords := cone42_coord_enclosures hz hd
  refine ⟨(positive_iff_coord _).mpr (fun j => RatInterval.positive (hcoords j) (hp j)), ?_, ?_⟩
  · rw [cone42_reconstruction, hroot, zero_div, neg_zero]
  · simpa only [detJ_f, cone42_jac_eq] using
      jacobianBoxChecks_sound cone42JacExpr (cone42Point z) (cone42CoordBoxes (cone42Box i))
        hcoords hj

/-- The explicit eleven-reaction 42-universe network has five ordered positive
nondegenerate steady states, with Routh–Hurwitz stability at indices 0, 2, and 4. -/
theorem exists_cone42_m11_five_nondeg_pos_ss_tristable :
    (∀ e, 0 ≤ cone42Rates e) ∧
    (∀ e, molecularity e.val.2 > 2 → cone42Rates e = 0) ∧
    Nat.card (Function.support cone42Rates) = 11 ∧
    ∃ u : Fin 5 → State, Function.Injective u ∧ StrictMono (fun i => (u i).2.2) ∧
      (∀ i, IsNondegeneratePosSS cone42Rates (u i)) ∧
      (∀ i, RouthHurwitzStable (J_f cone42Rates (u i)) ↔ i.val % 2 = 0) ∧
      (∀ i, if i.val % 2 = 0 then detJ_f cone42Rates (u i) < 0
        else 0 < detJ_f cone42Rates (u i)) := by
  refine ⟨cone42Rates_nonneg, cone42Rates_restricted, cone42Rates_card, ?_⟩
  simpa only [cone42Stable, decide_eq_true_eq] using cone42_steady_states

/-! ## Eight-reaction witness -/

/-- C → A, B → AC, B → AB, BC → ∅, A → ∅, AC → BC, AB → BC, ∅ → C,
in the order of the integer-rate certificate. -/
def cone42M8Reaction (i : Fin 8) : StdReaction :=
  (![⟨(3, 1), by decide⟩, ⟨(2, 5), by decide⟩, ⟨(2, 4), by decide⟩, ⟨(6, 0), by decide⟩,
    ⟨(1, 0), by decide⟩, ⟨(5, 6), by decide⟩, ⟨(4, 6), by decide⟩,
    ⟨(0, 3), by decide⟩] : Fin 8 → StdReaction) i

def cone42M8RateList : Fin 8 → ℕ := ![422, 179, 1027, 1920, 628, 2830, 1, 16]

noncomputable def cone42M8Rates : StdReaction → ℝ :=
  liftRates cone42M8Reaction (fun i => (cone42M8RateList i : ℝ))

private theorem cone42M8Reaction_injective : Function.Injective cone42M8Reaction := by decide

private theorem cone42M8RateList_pos (i : Fin 8) : 0 < (cone42M8RateList i : ℝ) := by
  fin_cases i <;> norm_num [cone42M8RateList]

private theorem cone42M8Rates_restricted (e : StdReaction) (he : molecularity e.val.2 > 2) :
    cone42M8Rates e = 0 := by
  by_contra hn
  have hp : ∀ i, molecularity (cone42M8Reaction i).val.2 ≤ 2 := by decide
  have hs : e ∈ Function.support cone42M8Rates := hn
  rw [show Function.support cone42M8Rates = Set.range cone42M8Reaction from
    liftRates_support cone42M8Reaction _ cone42M8Reaction_injective cone42M8RateList_pos] at hs
  obtain ⟨i, rfl⟩ := hs
  exact (not_lt_of_ge (hp i)) he

private theorem cone42M8_f (x y z : ℝ) :
    f cone42M8Rates (x, y, z) =
      (422 * z + 1206 * y - (628 + 2830 * z + y) * x,
       2830 * x * z - (179 + 1920 * z) * y,
       16 + 179 * y + x * y - 422 * z - 1920 * y * z) := by
  apply state_ext
  intro i
  simp only [f, coord_fromCoords, cone42M8Rates, mul_assoc, sum_liftRates]
  fin_cases i <;>
    norm_num [Fin.sum_univ_succ, cone42M8Reaction, cone42M8RateList, net, stoich, present,
      reactantComplex, monomial, coord] <;> ring

private def cone42M8JacExpr : Matrix Species Species (Expr Species) :=
  let c : ℚ → Expr Species := Expr.const
  let x := Expr.var 0
  let y := Expr.var 1
  let z := Expr.var 2
  !![-(c 628 + c 2830 * z + y), c 1206 - x, c 422 - c 2830 * x;
     c 2830 * z, -(c 179 + c 1920 * z), c 2830 * x - c 1920 * y;
     y, c 179 + x - c 1920 * z, -(c 422 + c 1920 * y)]

private theorem cone42M8_jac_eq (u : State) :
    J_f cone42M8Rates u = evalJacobian cone42M8JacExpr u := by
  ext i j
  simp only [J_f, cone42M8Rates, mul_assoc, sum_liftRates, evalJacobian]
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.sum_univ_succ, cone42M8Reaction, cone42M8RateList, net, stoich, present,
      reactantComplex, dMonomial, cone42M8JacExpr, coord] <;> ring

private def cone42M8Denominator (z : ℝ) : ℝ := 2716800 * z ^ 2 - 551805 * z + 28103

private theorem cone42M8Denominator_pos (z : ℝ) : 0 < cone42M8Denominator z := by
  unfold cone42M8Denominator
  nlinarith only [sq_nonneg (5433600 * z - 551805)]

private noncomputable def cone42M8Point (z : ℝ) : State :=
  ((7680 * z + 716) / cone42M8Denominator z, 11320 * z / cone42M8Denominator z, z)

private def cone42M8Polynomial (z : ℝ) : ℝ :=
  1557391472640000 * z ^ 5 - 662162702688000 * z ^ 4 + 111704152308075 * z ^ 3 -
    9337213216230 * z ^ 2 + 386284975159 * z - 6318228872

/-- The second equation and the sum of the first and third determine the
reconstruction. The residual is evaluated in the original mass-action field. -/
private theorem cone42M8_reconstruction (z : ℝ) :
    f cone42M8Rates (cone42M8Point z) =
      (2 * cone42M8Polynomial z / cone42M8Denominator z ^ 2,
       0, -(2 * cone42M8Polynomial z / cone42M8Denominator z ^ 2)) := by
  have hd := (cone42M8Denominator_pos z).ne'
  rw [cone42M8Point, cone42M8_f]
  apply state_ext
  intro i
  fin_cases i <;> simp [coord] <;> field_simp [hd] <;>
    simp only [cone42M8Denominator, cone42M8Polynomial] <;> ring

private theorem cone42M8_ss_iff (x y z : ℝ) :
    f cone42M8Rates (x, y, z) = (0, 0, 0) ↔
      (x, y, z) = cone42M8Point z ∧ cone42M8Polynomial z = 0 := by
  constructor
  · intro hf
    have h := hf
    rw [cone42M8_f, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨h₁, h₂, h₃⟩ := h
    have hsum : 16 + (1385 - 1920 * z) * y - (628 + 2830 * z) * x = 0 := by
      linear_combination h₁ + h₃
    -- With the sum equation first, the determinant of the system is 4 * D(z).
    have hx : cone42M8Denominator z * x = 7680 * z + 716 := by
      unfold cone42M8Denominator
      linear_combination -(179 + 1920 * z) / 4 * hsum - (1385 - 1920 * z) / 4 * h₂
    have hy : cone42M8Denominator z * y = 11320 * z := by
      unfold cone42M8Denominator
      linear_combination -(2830 * z) / 4 * hsum - (628 + 2830 * z) / 4 * h₂
    have hd := (cone42M8Denominator_pos z).ne'
    have hpoint : (x, y, z) = cone42M8Point z := by
      rw [cone42M8Point]
      exact Prod.ext ((eq_div_iff hd).mpr (by simpa only [mul_comm] using hx))
        (Prod.ext ((eq_div_iff hd).mpr (by simpa only [mul_comm] using hy)) rfl)
    rw [hpoint, cone42M8_reconstruction, Prod.mk.injEq] at hf
    have hroot := (div_eq_iff (pow_ne_zero 2 hd)).mp hf.1
    exact ⟨hpoint, by linarith only [hroot]⟩
  · rintro ⟨hpoint, hroot⟩
    rw [hpoint, cone42M8_reconstruction, hroot, mul_zero, zero_div, neg_zero]

private def cone42M8Box (i : Fin 5) : RatInterval :=
  let lower : ℚ := ![5823843, 8006379, 8836394, 9702225, 10148579] i
  ⟨lower / 100000000, (lower + 1) / 100000000⟩

private theorem cone42M8_roots (i : Fin 5) :
    ∃ z, (cone42M8Box i).Contains z ∧ cone42M8Polynomial z = 0 := by
  have hc : Continuous cone42M8Polynomial := by unfold cone42M8Polynomial; fun_prop
  apply root_in_box _ hc
  · fin_cases i <;> norm_num [cone42M8Box]
  · fin_cases i <;> norm_num [cone42M8Box, cone42M8Polynomial]

private theorem cone42M8_boxes_ordered (i j : Fin 5) (h : i < j) :
    (cone42M8Box i).hi < (cone42M8Box j).lo := by
  revert i j
  decide +kernel

private def cone42M8DenExpr : Expr Unit :=
  let z := Expr.var ()
  Expr.const 2716800 * z * z - Expr.const 551805 * z + Expr.const 28103

private def cone42M8NxExpr : Expr Unit := Expr.const 7680 * Expr.var () + Expr.const 716

private def cone42M8NyExpr : Expr Unit := Expr.const 11320 * Expr.var ()

private def cone42M8DenBox (b : RatInterval) : RatInterval :=
  Expr.bounds (fun _ => b) cone42M8DenExpr

private def cone42M8CoordBoxes (b : RatInterval) (i : Species) : RatInterval :=
  let d := cone42M8DenBox b
  ![divideByPositive (Expr.bounds (fun _ => b) cone42M8NxExpr) d,
    divideByPositive (Expr.bounds (fun _ => b) cone42M8NyExpr) d, b] i

private theorem cone42M8_coord_enclosures {b : RatInterval} {z : ℝ}
    (hz : b.Contains z) (hd : 0 < (cone42M8DenBox b).lo) (i : Species) :
    (cone42M8CoordBoxes b i).Contains (coord (cone42M8Point z) i) := by
  have den : Expr.eval (fun _ => z) cone42M8DenExpr = cone42M8Denominator z := by
    norm_num [cone42M8DenExpr, cone42M8Denominator, pow_two, mul_assoc]
  have hden : (cone42M8DenBox b).Contains (cone42M8Denominator z) := by
    simpa only [cone42M8DenBox, den] using Expr.bounds_sound _ _ (fun _ => hz) cone42M8DenExpr
  have hx : (Expr.bounds (fun _ => b) cone42M8NxExpr).Contains (7680 * z + 716) := by
    simpa [cone42M8NxExpr] using Expr.bounds_sound _ _ (fun _ => hz) cone42M8NxExpr
  have hy : (Expr.bounds (fun _ => b) cone42M8NyExpr).Contains (11320 * z) := by
    simpa [cone42M8NyExpr] using Expr.bounds_sound _ _ (fun _ => hz) cone42M8NyExpr
  fin_cases i
  · exact contains_divideByPositive hx hden hd
  · exact contains_divideByPositive hy hden hd
  · exact hz

private def cone42M8Stable (i : Fin 5) : Bool := decide (i.val % 2 = 0)

set_option maxRecDepth 4096 in
private theorem cone42M8_boxes_checked (i : Fin 5) :
    0 < (cone42M8DenBox (cone42M8Box i)).lo ∧
    (∀ j, 0 < (cone42M8CoordBoxes (cone42M8Box i) j).lo) ∧
    jacobianBoxChecks cone42M8JacExpr (cone42M8CoordBoxes (cone42M8Box i)) (cone42M8Stable i) := by
  fin_cases i <;> unfold jacobianBoxChecks <;> decide +kernel

private theorem cone42M8_steady_states :
    ∃ u : Fin 5 → State, Function.Injective u ∧ StrictMono (fun i => (u i).2.2) ∧
      (∀ i, IsNondegeneratePosSS cone42M8Rates (u i)) ∧
      (∀ i, RouthHurwitzStable (J_f cone42M8Rates (u i)) ↔ cone42M8Stable i = true) ∧
      (∀ i, if cone42M8Stable i then detJ_f cone42M8Rates (u i) < 0
        else 0 < detJ_f cone42M8Rates (u i)) := by
  apply exists_ordered_steady_states_from_boxes cone42M8Rates cone42M8Polynomial cone42M8Point
    (fun _ => rfl) cone42M8Box cone42M8Stable cone42M8_roots cone42M8_boxes_ordered
  intro i z hz hroot
  obtain ⟨hd, hp, hj⟩ := cone42M8_boxes_checked i
  have hcoords := cone42M8_coord_enclosures hz hd
  refine ⟨(positive_iff_coord _).mpr (fun j => RatInterval.positive (hcoords j) (hp j)), ?_, ?_⟩
  · rw [cone42M8_reconstruction, hroot, mul_zero, zero_div, neg_zero]
  · simpa only [detJ_f, cone42M8_jac_eq] using
      jacobianBoxChecks_sound cone42M8JacExpr (cone42M8Point z) (cone42M8CoordBoxes (cone42M8Box i))
        hcoords hj

/-- The explicit eight-reaction 42-universe network has five ordered positive
nondegenerate steady states, with Routh–Hurwitz stability at indices 0, 2, and 4. -/
theorem exists_cone42_m8_five_nondeg_pos_ss_tristable :
    (∀ e, 0 ≤ cone42M8Rates e) ∧
    (∀ e, molecularity e.val.2 > 2 → cone42M8Rates e = 0) ∧
    Nat.card (Function.support cone42M8Rates) = 8 ∧
    ∃ u : Fin 5 → State, Function.Injective u ∧ StrictMono (fun i => (u i).2.2) ∧
      (∀ i, IsNondegeneratePosSS cone42M8Rates (u i)) ∧
      (∀ i, RouthHurwitzStable (J_f cone42M8Rates (u i)) ↔ i.val % 2 = 0) ∧
      (∀ i, if i.val % 2 = 0 then detJ_f cone42M8Rates (u i) < 0
        else 0 < detJ_f cone42M8Rates (u i)) := by
  refine ⟨liftRates_nonneg cone42M8Reaction _ cone42M8RateList_pos, cone42M8Rates_restricted,
    liftRates_card cone42M8Reaction _ cone42M8Reaction_injective cone42M8RateList_pos, ?_⟩
  simpa only [cone42M8Stable, decide_eq_true_eq] using cone42M8_steady_states

/-- Every positive steady state of the explicit eight-reaction network is one of
the five certified points, in increasing third-coordinate order. The determinant
signs and strict Routh–Hurwitz stability refer to the original mass-action field. -/
theorem exists_cone42_m8_exactly_five_pos_ss_tristable :
    (∀ e, 0 ≤ cone42M8Rates e) ∧
    (∀ e, molecularity e.val.2 > 2 → cone42M8Rates e = 0) ∧
    Nat.card (Function.support cone42M8Rates) = 8 ∧
    ∃ u : Fin 5 → State, Function.Injective u ∧ StrictMono (fun i => (u i).2.2) ∧
      (∀ v, Positive v ∧ f cone42M8Rates v = (0, 0, 0) ↔ ∃ i, v = u i) ∧
      (∀ i, IsNondegeneratePosSS cone42M8Rates (u i)) ∧
      (∀ i, RouthHurwitzStable (J_f cone42M8Rates (u i)) ↔ i.val % 2 = 0) ∧
      (∀ i, if i.val % 2 = 0 then detJ_f cone42M8Rates (u i) < 0
        else 0 < detJ_f cone42M8Rates (u i)) := by
  obtain ⟨hnonneg, hrestricted, hcard, u, hinj, hmono, hss, hstable, hdet⟩ :=
    exists_cone42_m8_five_nondeg_pos_ss_tristable
  refine ⟨hnonneg, hrestricted, hcard, u, hinj, hmono, ?_, hss, hstable, hdet⟩
  let p : Polynomial ℝ :=
    Polynomial.C 1557391472640000 * Polynomial.X ^ 5 -
      Polynomial.C 662162702688000 * Polynomial.X ^ 4 +
      Polynomial.C 111704152308075 * Polynomial.X ^ 3 -
      Polynomial.C 9337213216230 * Polynomial.X ^ 2 + Polynomial.C 386284975159 * Polynomial.X -
      Polynomial.C 6318228872
  have heval (z : ℝ) : p.eval z = cone42M8Polynomial z := by
    simp [p, cone42M8Polynomial]
  have hp : p ≠ 0 := by
    intro hz
    have h := heval 0
    rw [hz] at h
    norm_num [cone42M8Polynomial] at h
  have hdegree : p.natDegree ≤ 5 := by
    dsimp only [p]
    compute_degree!
  have hpoint (i : Fin 5) : u i = cone42M8Point (u i).2.2 ∧ p.eval (u i).2.2 = 0 := by
    rw [heval]
    exact (cone42M8_ss_iff _ _ _).mp (hss i).2.1
  intro v
  constructor
  · rintro ⟨_, hf⟩
    obtain ⟨hv, hroot⟩ := (cone42M8_ss_iff v.1 v.2.1 v.2.2).mp hf
    obtain ⟨i, hi⟩ := eq_root_of_natDegree_le hp hdegree hmono.injective
      (fun i => (hpoint i).2) ((heval v.2.2).trans hroot)
    refine ⟨i, ?_⟩
    calc
      v = cone42M8Point v.2.2 := hv
      _ = cone42M8Point (u i).2.2 := congrArg cone42M8Point hi
      _ = u i := (hpoint i).1.symm
  · rintro ⟨i, rfl⟩
    exact ⟨(hss i).1, (hss i).2.1⟩

/-- ∅ → A, B → ∅, AB → ∅, AB → BC, C → AB, AC → ∅, BC → AC. -/
def cone42M7Reaction : Fin 7 → StdReaction42 :=
  ![⟨⟨(0, 1), by decide⟩, by decide⟩, ⟨⟨(2, 0), by decide⟩, by decide⟩,
    ⟨⟨(4, 0), by decide⟩, by decide⟩, ⟨⟨(4, 6), by decide⟩, by decide⟩,
    ⟨⟨(3, 4), by decide⟩, by decide⟩, ⟨⟨(5, 0), by decide⟩, by decide⟩,
    ⟨⟨(6, 5), by decide⟩, by decide⟩]

def cone42M7RateList : Fin 7 → ℕ := ![1, 1, 3, 9, 12, 1, 1]

private abbrev cone42M7StdReaction (i : Fin 7) : StdReaction := (cone42M7Reaction i).val

noncomputable def cone42M7Rates : StdReaction → ℝ :=
  liftRates (fun i => (cone42M7Reaction i).val) (fun i => (cone42M7RateList i : ℝ))

private theorem cone42M7StdReaction_injective : Function.Injective cone42M7StdReaction := by decide

private theorem cone42M7RateList_pos (i : Fin 7) : 0 < (cone42M7RateList i : ℝ) := by
  fin_cases i <;> norm_num [cone42M7RateList]

private theorem cone42M7Rates_support :
    Function.support cone42M7Rates = Set.range cone42M7StdReaction :=
  liftRates_support cone42M7StdReaction _ cone42M7StdReaction_injective cone42M7RateList_pos

theorem cone42M7Rates_card42 :
    Nat.card (Function.support (fun e : StdReaction42 => cone42M7Rates e.val)) = 7 := by
  have hs : Function.support (fun e : StdReaction42 => cone42M7Rates e.val) =
      Set.range cone42M7Reaction := by
    ext e
    change e.val ∈ Function.support cone42M7Rates ↔ e ∈ Set.range cone42M7Reaction
    rw [cone42M7Rates_support]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨i, Subtype.ext hi⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i, rfl⟩
  have hinj : Function.Injective cone42M7Reaction := fun _ _ h =>
    cone42M7StdReaction_injective (congrArg Subtype.val h)
  rw [hs]
  simpa using (Nat.card_congr (Equiv.ofInjective cone42M7Reaction hinj)).symm

private theorem cone42M7Rates_restricted (e : StdReaction) (he : molecularity e.val.2 > 2) :
    cone42M7Rates e = 0 := by
  by_contra hn
  have hs : e ∈ Function.support cone42M7Rates := hn
  rw [cone42M7Rates_support] at hs
  obtain ⟨i, rfl⟩ := hs
  exact (not_lt_of_ge (cone42M7Reaction i).property) he

private theorem cone42M7Rates_apply (i : Fin 7) :
    cone42M7Rates (cone42M7StdReaction i) = cone42M7RateList i := by
  simp [cone42M7Rates, liftRates, cone42M7StdReaction_injective.eq_iff]

theorem cone42M7Rates_nat_bound (e : StdReaction) :
    ∃ n : ℕ, n ≤ 12 ∧ cone42M7Rates e = n := by
  by_cases he : e ∈ Set.range cone42M7StdReaction
  · obtain ⟨i, rfl⟩ := he
    exact ⟨cone42M7RateList i, by fin_cases i <;> decide, cone42M7Rates_apply i⟩
  · have hz : cone42M7Rates e = 0 := by
      by_contra hn
      exact he (cone42M7Rates_support ▸ hn)
    exact ⟨0, Nat.zero_le _, by simpa only [Nat.cast_zero] using hz⟩

theorem cone42M7Rates_max :
    ∃ e : StdReaction42, cone42M7Rates e.val = 12 := by
  exact ⟨cone42M7Reaction 4, by simpa [cone42M7RateList] using cone42M7Rates_apply 4⟩

theorem cone42M7_f (x y z : ℝ) :
    f cone42M7Rates (x, y, z) =
      (1 - 12 * x * y - x * z + y * z + 12 * z,
       -3 * x * y - y * z - y + 12 * z, 9 * x * y - x * z - 12 * z) := by
  apply state_ext
  intro i
  simp only [f, coord_fromCoords, cone42M7Rates, mul_assoc, sum_liftRates]
  fin_cases i <;>
    norm_num [Fin.sum_univ_succ, cone42M7StdReaction, cone42M7Reaction, cone42M7RateList,
      net, stoich, present, reactantComplex, monomial, coord] <;> ring

private def cone42M7JacExpr : Matrix Species Species (Expr Species) :=
  let c : ℚ → Expr Species := Expr.const
  let x := Expr.var 0
  let y := Expr.var 1
  let z := Expr.var 2
  !![-(c 12 * y + z), -(c 12 * x) + z, -x + y + c 12;
     -(c 3 * y), -(c 3 * x + z + c 1), c 12 - y;
     c 9 * y - z, c 9 * x, -(x + c 12)]

private theorem cone42M7_jac_eq (u : State) :
    J_f cone42M7Rates u = evalJacobian cone42M7JacExpr u := by
  ext i j
  simp only [J_f, cone42M7Rates, mul_assoc, sum_liftRates, evalJacobian]
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.sum_univ_succ, cone42M7StdReaction, cone42M7Reaction, cone42M7RateList,
      net, stoich, present, reactantComplex, dMonomial, cone42M7JacExpr, coord] <;> ring

def cone42M7H (x : ℝ) : ℝ := -3 * x ^ 2 + 71 * x - 12

noncomputable def cone42M7Point (x : ℝ) : State :=
  (x, cone42M7H x / (9 * x), cone42M7H x / (x + 12))

def cone42M7Polynomial (x : ℝ) : ℝ :=
  72 * x ^ 4 - 1809 * x ^ 3 + 2818 * x ^ 2 - 1164 * x + 144

theorem cone42M7_reconstruction {x : ℝ} (hx : 0 < x) :
    f cone42M7Rates (cone42M7Point x) =
      (cone42M7Polynomial x / (9 * x * (x + 12)), 0, 0) := by
  have hd : x + 12 ≠ 0 := by positivity
  rw [cone42M7Point, cone42M7_f]
  apply state_ext
  intro i
  fin_cases i <;> simp [coord] <;> field_simp [hx.ne', hd] <;>
    simp only [cone42M7H, cone42M7Polynomial] <;> ring

theorem cone42M7_pos_ss_iff (x y z : ℝ) (hpos : Positive (x, y, z)) :
    f cone42M7Rates (x, y, z) = (0, 0, 0) ↔
      (x, y, z) = cone42M7Point x ∧ cone42M7Polynomial x = 0 := by
  have hx := hpos.1
  have hx9 : 0 < 9 * x := by positivity
  have hd : 0 < x + 12 := by positivity
  constructor
  · intro h
    have hf := h
    rw [cone42M7_f, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨_, hb, hc⟩ := h
    have hzH : z * (cone42M7H x - (x + 12) * z) = 0 := by
      unfold cone42M7H
      linear_combination (9 * x) * hb + (3 * x + z + 1) * hc
    have hH := (mul_eq_zero.mp hzH).resolve_left hpos.2.2.ne'
    have hpoint : (x, y, z) = cone42M7Point x := by
      refine Prod.ext rfl (Prod.ext ((eq_div_iff hx9.ne').mpr ?_) ((eq_div_iff hd.ne').mpr ?_))
      · linear_combination hc - hH
      · linear_combination -hH
    refine ⟨hpoint, ?_⟩
    rw [hpoint, cone42M7_reconstruction hx, Prod.mk.injEq] at hf
    exact (div_eq_zero_iff.mp hf.1).resolve_right (mul_pos hx9 hd).ne'
  · rintro ⟨hpoint, hP⟩
    rw [hpoint, cone42M7_reconstruction hx, hP, zero_div]

private def cone42M7Box (i : Fin 4) : RatInterval :=
  let lower : ℚ := ![26795563, 29612676, 107311702, 2348780057] i
  ⟨lower / 100000000, (lower + 1) / 100000000⟩

private theorem cone42M7_roots (i : Fin 4) :
    ∃ x, (cone42M7Box i).Contains x ∧ cone42M7Polynomial x = 0 := by
  have hc : Continuous cone42M7Polynomial := by unfold cone42M7Polynomial; fun_prop
  apply root_in_box _ hc
  · fin_cases i <;> norm_num [cone42M7Box]
  · fin_cases i <;> norm_num [cone42M7Box, cone42M7Polynomial]

private theorem cone42M7_boxes_ordered (i j : Fin 4) (h : i < j) :
    (cone42M7Box i).hi < (cone42M7Box j).lo := by
  revert i j
  decide +kernel

private def cone42M7HExpr : Expr Unit :=
  let x := Expr.var ()
  Expr.const (-3) * x * x + Expr.const 71 * x - Expr.const 12

private def cone42M7HBox (b : RatInterval) : RatInterval :=
  Expr.bounds (fun _ => b) cone42M7HExpr

private def cone42M7YDenBox (b : RatInterval) : RatInterval := (point 9).mul b

private def cone42M7ZDenBox (b : RatInterval) : RatInterval := b.add (point 12)

private def cone42M7CoordBoxes (b : RatInterval) : Species → RatInterval :=
  ![b, divideByPositive (cone42M7HBox b) (cone42M7YDenBox b),
       divideByPositive (cone42M7HBox b) (cone42M7ZDenBox b)]

private theorem cone42M7_coord_enclosures {b : RatInterval} {x : ℝ} (hx : b.Contains x)
    (hy : 0 < (cone42M7YDenBox b).lo) (hz : 0 < (cone42M7ZDenBox b).lo) (i : Species) :
    (cone42M7CoordBoxes b i).Contains (coord (cone42M7Point x) i) := by
  have heval : Expr.eval (fun _ => x) cone42M7HExpr = cone42M7H x := by
    norm_num [cone42M7HExpr, cone42M7H, pow_two, mul_assoc]
  have hH : (cone42M7HBox b).Contains (cone42M7H x) := by
    simpa only [cone42M7HBox, heval] using
      Expr.bounds_sound (fun _ => x) (fun _ => b) (fun _ => hx) cone42M7HExpr
  have hyden : (cone42M7YDenBox b).Contains (9 * x) := by
    simpa [cone42M7YDenBox] using contains_mul (contains_point 9) hx
  have hzden : (cone42M7ZDenBox b).Contains (x + 12) := by
    simpa [cone42M7ZDenBox] using contains_add hx (contains_point 12)
  fin_cases i
  · exact hx
  · exact contains_divideByPositive hH hyden hy
  · exact contains_divideByPositive hH hzden hz

private def cone42M7Stable (i : Fin 4) : Bool := decide (i.val % 2 = 0)

set_option maxRecDepth 4096 in
private theorem cone42M7_boxes_checked (i : Fin 4) :
    0 < (cone42M7YDenBox (cone42M7Box i)).lo ∧
    0 < (cone42M7ZDenBox (cone42M7Box i)).lo ∧
    (∀ j, 0 < (cone42M7CoordBoxes (cone42M7Box i) j).lo) ∧
    jacobianBoxChecks cone42M7JacExpr (cone42M7CoordBoxes (cone42M7Box i)) (cone42M7Stable i) := by
  fin_cases i <;> unfold jacobianBoxChecks <;> decide +kernel

/-- Four positive nondegenerate steady states in increasing first-coordinate order,
with strict Routh–Hurwitz stability at indices 0 and 2. -/
theorem exists_cone42_m7_four_nondeg_pos_ss_bistable :
    (∀ e, 0 ≤ cone42M7Rates e) ∧
    (∀ e, molecularity e.val.2 > 2 → cone42M7Rates e = 0) ∧
    Nat.card (Function.support cone42M7Rates) = 7 ∧
    ∃ u : Fin 4 → State, Function.Injective u ∧ StrictMono (fun i => (u i).1) ∧
      (∀ i, IsNondegeneratePosSS cone42M7Rates (u i)) ∧
      (∀ i, RouthHurwitzStable (J_f cone42M7Rates (u i)) ↔ i.val % 2 = 0) ∧
      (∀ i, if i.val % 2 = 0 then detJ_f cone42M7Rates (u i) < 0
        else 0 < detJ_f cone42M7Rates (u i)) := by
  refine ⟨liftRates_nonneg cone42M7StdReaction _ cone42M7RateList_pos, cone42M7Rates_restricted,
    liftRates_card cone42M7StdReaction _ cone42M7StdReaction_injective cone42M7RateList_pos, ?_⟩
  choose x hx hroot using cone42M7_roots
  let u i := cone42M7Point (x i)
  have hmono : StrictMono (fun i => (u i).1) := by
    intro i j hij
    exact (hx i).2.trans_lt ((Rat.cast_lt.mpr (cone42M7_boxes_ordered i j hij)).trans_le (hx j).1)
  have hpoint (i : Fin 4) :
      IsNondegeneratePosSS cone42M7Rates (u i) ∧
      (RouthHurwitzStable (J_f cone42M7Rates (u i)) ↔ i.val % 2 = 0) ∧
      (if i.val % 2 = 0 then detJ_f cone42M7Rates (u i) < 0
        else 0 < detJ_f cone42M7Rates (u i)) := by
    obtain ⟨hyd, hzd, hp, hj⟩ := cone42M7_boxes_checked i
    have hcoords := cone42M7_coord_enclosures (hx i) hyd hzd
    have hpos := (positive_iff_coord _).mpr (fun j => RatInterval.positive (hcoords j) (hp j))
    obtain ⟨hdet, hstable⟩ := jacobianBoxChecks_sound cone42M7JacExpr (u i)
      (cone42M7CoordBoxes (cone42M7Box i)) hcoords hj
    simp only [cone42M7Stable, decide_eq_true_eq, ← cone42M7_jac_eq] at hdet hstable
    refine ⟨⟨hpos, ?_, ?_⟩, hstable, hdet⟩
    · change f cone42M7Rates (cone42M7Point (x i)) = _
      rw [cone42M7_reconstruction (x := x i) hpos.1, hroot i, zero_div]
    · split at hdet
      · exact hdet.ne
      · exact hdet.ne'
  exact ⟨u, fun _ _ h => hmono.injective (congrArg Prod.fst h), hmono,
    fun i => (hpoint i).1, fun i => (hpoint i).2.1, fun i => (hpoint i).2.2⟩

/-- Every positive steady state of the explicit seven-reaction network is one of
the four certified points, in increasing first-coordinate order. The determinant
signs and strict Routh–Hurwitz stability refer to the original mass-action field. -/
theorem exists_cone42_m7_exactly_four_pos_ss_bistable :
    (∀ e, 0 ≤ cone42M7Rates e) ∧
    (∀ e, molecularity e.val.2 > 2 → cone42M7Rates e = 0) ∧
    Nat.card (Function.support cone42M7Rates) = 7 ∧
    ∃ u : Fin 4 → State, Function.Injective u ∧ StrictMono (fun i => (u i).1) ∧
      (∀ v, Positive v ∧ f cone42M7Rates v = (0, 0, 0) ↔ ∃ i, v = u i) ∧
      (∀ i, IsNondegeneratePosSS cone42M7Rates (u i)) ∧
      (∀ i, RouthHurwitzStable (J_f cone42M7Rates (u i)) ↔ i.val % 2 = 0) ∧
      (∀ i, if i.val % 2 = 0 then detJ_f cone42M7Rates (u i) < 0
        else 0 < detJ_f cone42M7Rates (u i)) := by
  obtain ⟨hnonneg, hrestricted, hcard, u, hinj, hmono, hss, hstable, hdet⟩ :=
    exists_cone42_m7_four_nondeg_pos_ss_bistable
  refine ⟨hnonneg, hrestricted, hcard, u, hinj, hmono, ?_, hss, hstable, hdet⟩
  let p : Polynomial ℝ :=
    Polynomial.C 72 * Polynomial.X ^ 4 - Polynomial.C 1809 * Polynomial.X ^ 3 +
      Polynomial.C 2818 * Polynomial.X ^ 2 - Polynomial.C 1164 * Polynomial.X +
      Polynomial.C 144
  have heval (x : ℝ) : p.eval x = cone42M7Polynomial x := by
    simp [p, cone42M7Polynomial]
  have hp : p ≠ 0 := by
    intro hz
    have h := heval 0
    rw [hz] at h
    norm_num [cone42M7Polynomial] at h
  have hdegree : p.natDegree ≤ 4 := by
    dsimp only [p]
    compute_degree!
  have hpoint (i : Fin 4) : u i = cone42M7Point (u i).1 ∧ p.eval (u i).1 = 0 := by
    obtain ⟨hpos, hf, _⟩ := hss i
    rw [heval]
    exact (cone42M7_pos_ss_iff _ _ _ hpos).mp hf
  intro v
  constructor
  · rintro ⟨hpos, hf⟩
    obtain ⟨hv, hroot⟩ := (cone42M7_pos_ss_iff _ _ _ hpos).mp hf
    obtain ⟨i, hi⟩ := eq_root_of_natDegree_le hp hdegree hmono.injective
      (fun i => (hpoint i).2) ((heval v.1).trans hroot)
    exact ⟨i, hv.trans (hi ▸ (hpoint i).1.symm)⟩
  · rintro ⟨i, rfl⟩
    exact ⟨(hss i).1, (hss i).2.1⟩

theorem cone42M7_det_neg_iff_charpoly_root_re_neg (u : State) (hp : Positive u)
    (hf : f cone42M7Rates u = (0, 0, 0)) :
    detJ_f cone42M7Rates u < 0 ↔
      ∀ w : ℂ, (J_f cone42M7Rates u).charpoly.eval₂ _root_.Complex.ofRealHom w = 0 →
        w.re < 0 := by
  obtain ⟨p, hfield, hJ⟩ := sound_49_to_21 cone42M7Rates
    (liftRates_nonneg cone42M7StdReaction _ cone42M7RateList_pos)
  simp only [detJ_f, ← hJ]
  exact det_neg_iff_charpoly_root_re_neg p u ⟨hp, hfield ▸ hf⟩

end ZeroOneCRNT
