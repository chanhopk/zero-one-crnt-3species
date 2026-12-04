module

public import ZeroOneCRNT.StabilityCeilingResidual
public import ZeroOneCRNT.StabilityCeilingSingular
public import ZeroOneCRNT.SegreProjection
public import Mathlib.Analysis.Analytic.Order

set_option linter.style.header false

/-! Analytic orders and elimination along a connected positive graph. -/

@[expose] public section

namespace ZeroOneCRNT.StabilityCeilingMultiplicity

open Filter Set Polynomial StabilityCeilingGraph StabilityCeilingResidual StabilityCeilingSingular
open scoped Topology Matrix

/-- Restricting the third physical equation to the positive analytic graph gives
a real-analytic scalar function. -/
theorem residual_analytic {p : Coeff21} (g : PositiveGraph p) :
    AnalyticOnNhd ℝ (residual g) g.domain := by
  intro z hz
  have hx := g.x_analytic z hz
  have hy := g.y_analytic z hz
  unfold StabilityCeilingResidual.residual
  simp only [coord, f21_eq_rows, rowEval, numerator, Fin.isValue, denominator, Matrix.cons_val]
  fun_prop

/-- If a connected graph residual is nonzero somewhere, it has finite analytic
order at every point of its domain. -/
theorem residual_order_ne_top {p : Coeff21} (g : PositiveGraph p)
    (hg : OrdConnected g.domain) (hnz : ∃ z ∈ g.domain, residual g z ≠ 0)
    {z : ℝ} (hz : z ∈ g.domain) :
    analyticOrderAt (residual g) z ≠ ⊤ := by
  intro ht
  obtain ⟨w, hw, hne⟩ := hnz
  have he := (residual_analytic g).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    hg.isPreconnected hz (analyticOrderAt_eq_top.mp ht)
  exact hne (he hw)

/-- Finite analytic order yields the leading-order limit used by the scalar
stability criterion, after translating the root to the origin. -/
theorem leadingOrder_of_analyticOrder {f : ℝ → ℝ} {z : ℝ} {m : ℕ}
    (hf : AnalyticAt ℝ f z) (hm : analyticOrderAt f z = m) :
    ∃ a ≠ 0, LeadingOrder (fun t => f (z + t)) m a := by
  obtain ⟨u, hu, hne, he⟩ := hf.analyticOrderAt_eq_natCast.mp hm
  have htr : Tendsto (fun t : ℝ => z + t) (𝓝 (0 : ℝ)) (𝓝 z) := by
    have hc : ContinuousAt (fun t : ℝ => z + t) 0 := by fun_prop
    simpa only [add_zero] using hc.tendsto
  have hEq : (fun t => f (z + t) / t ^ m) =ᶠ[𝓝[≠] (0 : ℝ)] fun t => u (z + t) := by
    filter_upwards [htr.mono_left nhdsWithin_le_nhds |>.eventually he,
      self_mem_nhdsWithin] with t ht htne
    have ht0 : t ≠ 0 := htne
    simp only [add_sub_cancel_left, smul_eq_mul] at ht
    rw [ht, mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ ht0)]
  refine ⟨u z, hne, ?_⟩
  exact Tendsto.congr' hEq.symm
    ((hu.continuousAt.tendsto.comp htr).mono_left nhdsWithin_le_nhds)

private def withThird {R : Type*} (M : Matrix Species (Fin 4) R) (r : Fin 4 → R) :
    Matrix Species (Fin 4) R := fun i j => if i = 2 then r j else M i j

private theorem minors_along_row {R : Type*} [CommRing R]
    (M : Matrix Species (Fin 4) R) (c : Fin 4 → R) (t : R) (i : Fin 4) :
    segreSignedMinors (withThird M (fun j => M 2 j + t * c j)) i =
      segreSignedMinors M i + t * segreSignedMinors (withThird M c) i := by
  fin_cases i <;> simp [segreSignedMinors, Matrix.det_fin_three, withThird] <;> ring

private theorem eliminant_along_row {R : Type*} [CommRing R]
    (M : Matrix Species (Fin 4) R) (c : Fin 4 → R) (t : R) :
    segreEliminant (withThird M (fun j => M 2 j + t * c j)) =
      segreEliminant M + t * (segreEliminant (withThird M (fun j => M 2 j + c j)) -
        segreEliminant M - segreEliminant (withThird M c)) +
      t ^ 2 * segreEliminant (withThird M c) := by
  have h (i : Fin 4) := minors_along_row M c (1 : R) i
  simp only [one_mul] at h
  simp only [segreEliminant, minors_along_row, h]
  ring

private theorem lifted_third (M : Matrix Species (Fin 4) ℝ) (r : Fin 4 → ℝ)
    (x y : ℝ) :
    (withThird M r *ᵥ (![1, x, y, x * y] : Fin 4 → ℝ)) 2 =
      r 0 + r 1 * x + r 2 * y + r 3 * (x * y) := by
  simp [withThird, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  ring

private theorem exists_nonzero_replacement (M : Matrix Species (Fin 4) ℝ) (x y : ℝ)
    (hzero : ∀ i : Fin 2, (M *ᵥ (![1, x, y, x * y] : Fin 4 → ℝ)) i.castSucc = 0)
    (hdet : (M 0 1 + y * M 0 3) * (M 1 2 + x * M 1 3) -
      (M 0 2 + x * M 0 3) * (M 1 1 + y * M 1 3) ≠ 0) :
    ∃ r, segreEliminant (withThird M r) ≠ 0 := by
  let r : Fin 4 → ℝ := ![x * y, -y, -x, 1]
  let e : Fin 4 → ℝ := ![1, 0, 0, 0]
  let detL := (M 0 1 + y * M 0 3) * (M 1 2 + x * M 1 3) -
    (M 0 2 + x * M 0 3) * (M 1 1 + y * M 1 3)
  have h0 : M 0 0 = -(M 0 1 * x + M 0 2 * y + M 0 3 * (x * y)) := by
    have h := hzero 0
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.castSucc] at h
    linarith only [h]
  have h1 : M 1 0 = -(M 1 1 * x + M 1 2 * y + M 1 3 * (x * y)) := by
    have h := hzero 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.castSucc] at h
    linarith only [h]
  have hmix : segreEliminant (withThird M (r + e)) - segreEliminant (withThird M r) -
      segreEliminant (withThird M e) = -detL ^ 2 := by
    simp [segreEliminant, segreSignedMinors, Matrix.det_fin_three, withThird, r, e, detL,
      h0, h1]
    ring
  by_contra! h
  rw [h _, h _, h _] at hmix
  exact hdet (by nlinarith only [hmix, sq_nonneg detL])

private theorem exists_positive_nonzero_perturbation (M : Matrix Species (Fin 4) ℝ)
    (hn : ∃ r, segreEliminant (withThird M r) ≠ 0) :
    ∃ c : Fin 4 → ℝ, (∀ j, 0 < c j) ∧
      segreEliminant (withThird M (fun j => M 2 j + c j)) ≠ 0 := by
  obtain ⟨r, hr⟩ := hn
  by_contra! h
  let c (t : ℝ) (j : Fin 4) : ℝ := 1 + t * (r j - M 2 j - 1)
  let F (t : ℝ) := segreEliminant (withThird M (fun j => M 2 j + c t j))
  have hF : AnalyticOnNhd ℝ F univ := by
    intro t _
    simp only [segreEliminant, segreSignedMinors, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue,
      Matrix.det_fin_three, Matrix.submatrix_apply, withThird, id_eq, Fin.reduceEq, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, neg_sub, F, c]
    fun_prop
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), F t = 0 := by
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ j, 0 < c t j := by
      apply eventually_all.mpr
      intro j
      have hc : ContinuousAt (fun t => c t j) 0 := by dsimp [c]; fun_prop
      apply hc.eventually
      exact Ioi_mem_nhds (by simp [c])
    filter_upwards [hev] with t ht
    exact h (c t) ht
  have he := hF.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (isPreconnected_univ : IsPreconnected (univ : Set ℝ)) (mem_univ 0) hnear
  have h1 : F 1 = 0 := he (mem_univ 1)
  have hs : (fun j => M 2 j + c 1 j) = r := by funext j; dsimp [c]; ring
  exact hr (by simpa only [F, hs] using h1)

private theorem exists_positive_projected_perturbation {p : Coeff21} (g : PositiveGraph p)
    {z : ℝ} (hz : z ∈ g.domain) :
    let M := (projectedMatrix p 2).map (Polynomial.eval z)
    ∃ c : Fin 4 → ℝ, (∀ j, 0 < c j) ∧
      segreEliminant (withThird M (fun j => M 2 j + c j)) ≠ 0 := by
  dsimp only
  let M := (projectedMatrix p 2).map (Polynomial.eval z)
  let x := g.x z
  let y := g.y z
  have hV : M *ᵥ (![1, x, y, x * y] : Fin 4 → ℝ) = coord (f21 p (x, y, z)) :=
    projectedMatrix_mulVec p 2 (x, y, z)
  have hxy := (g.positive_pair_iff z x y).mpr ⟨hz, rfl, rfl⟩
  apply exists_positive_nonzero_perturbation M
  apply exists_nonzero_replacement M x y
  · intro i
    fin_cases i
    · exact (congrFun hV 0).trans hxy.2.2.2.1
    · exact (congrFun hV 1).trans hxy.2.2.2.2
  · let J := J21 p (x, y, z)
    have hcol := projectedPartials_eq_J21_columns p 2 (x, y, z)
    have hU (i : Species) : M i 1 + y * M i 3 = J i 0 := by
      have h := congrFun (congrFun hcol (0 : Fin 2)) i
      change SegreFiber.partialU M y i = J i 0 at h
      simpa [SegreFiber.partialU, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, mul_comm] using h
    have hW (i : Species) : M i 2 + x * M i 3 = J i 1 := by
      have h := congrFun (congrFun hcol (1 : Fin 2)) i
      change SegreFiber.partialV M x i = J i 1 at h
      simpa [SegreFiber.partialV, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, mul_comm] using h
    rw [hU, hW, hW, hU]
    have h := g.block_det_pos z hz
    change 0 < (J.submatrix (Fin.castSucc : Fin 2 → Species) Fin.castSucc).det at h
    rw [Matrix.det_fin_two] at h
    exact h.ne'

private theorem eval_at_analytic (P : ℝ[X]) (z : ℝ) : AnalyticAt ℝ P.eval z := by
  induction P using Polynomial.induction_on' with
  | add a b ha hb => exact (ha.add hb).congr (.of_forall fun _ => eval_add.symm)
  | monomial n a =>
    have h : AnalyticAt ℝ (fun t : ℝ => a * t ^ n) z := by fun_prop
    exact h.congr (.of_forall fun _ => eval_monomial.symm)

private theorem column_degrees (p : Coeff21) (i : Species) (j : Fin 4) :
    ((projectedMatrix p 2) i j).natDegree ≤ if j = 3 then 0 else 1 := by
  have h (a b : ℝ) : (C a + C b * X).natDegree ≤ 1 := by
    apply natDegree_add_le_of_degree_le
    · simp
    · simpa only [pow_one] using natDegree_C_mul_X_pow_le b 1
  fin_cases j
  · exact h _ _
  · exact h _ _
  · exact h _ _
  · exact (natDegree_C (signed p i (rowReactant 2 3))).le

private theorem shifted_eliminant_degree (p : Coeff21) (c : Fin 4 → ℝ) :
    (segreEliminant (withThird (projectedMatrix p 2)
      (fun j => projectedMatrix p 2 2 j + C (c j)))).natDegree ≤ 5 := by
  let M := projectedMatrix p 2
  have h (i : Species) (j : Fin 4) :
      (withThird M (fun j => M 2 j + C (c j)) i j).natDegree ≤
        if j = 3 then 0 else 1 := by
    by_cases hi : i = 2
    · simp only [withThird, ite_eq_left hi]
      exact natDegree_add_le_of_degree_le (column_degrees p 2 j) (by simp)
    · simpa only [withThird, ite_eq_right hi] using column_degrees p i j
  apply segreEliminant_natDegree_le
  · intro i j
    exact (h i j).trans (by split <;> omega)
  · intro i
    exact Nat.eq_zero_of_le_zero (h i 3)

private theorem direction_eliminant_degree (p : Coeff21) (c : Fin 4 → ℝ) :
    (segreEliminant (withThird (projectedMatrix p 2) (fun j => C (c j)))).natDegree ≤ 5 := by
  let M := projectedMatrix p 2
  have h (i : Species) (j : Fin 4) :
      (withThird M (fun j => C (c j)) i j).natDegree ≤ if j = 3 then 0 else 1 := by
    by_cases hi : i = 2
    · simp [withThird, hi]
    · simpa only [withThird, ite_eq_right hi] using column_degrees p i j
  apply segreEliminant_natDegree_le
  · intro i j
    exact (h i j).trans (by split <;> omega)
  · intro i
    exact Nat.eq_zero_of_le_zero (h i 3)

private theorem eval_withThird (M : Matrix Species (Fin 4) ℝ[X]) (r : Fin 4 → ℝ[X])
    (z : ℝ) : (withThird M r).map (Polynomial.eval z) =
      withThird (M.map (Polynomial.eval z)) (fun j => (r j).eval z) := by
  ext i j
  by_cases hi : i = 2 <;> simp [withThird, hi]

private noncomputable def rowOnGraph {p : Coeff21} (g : PositiveGraph p) (c : Fin 4 → ℝ)
    (z : ℝ) : ℝ :=
  c 0 + c 1 * g.x z + c 2 * g.y z + c 3 * (g.x z * g.y z)

private theorem rowOnGraph_pos {p : Coeff21} (g : PositiveGraph p) {c : Fin 4 → ℝ}
    (hc : ∀ j, 0 < c j) {z : ℝ} (hz : z ∈ g.domain) : 0 < rowOnGraph g c z := by
  obtain ⟨_, hx, hy⟩ := g.positive_of_mem z hz
  unfold rowOnGraph
  exact add_pos (add_pos (add_pos (hc 0) (mul_pos (hc 1) hx)) (mul_pos (hc 2) hy))
    (mul_pos (hc 3) (mul_pos hx hy))

private theorem rowOnGraph_analytic {p : Coeff21} (g : PositiveGraph p) (c : Fin 4 → ℝ) :
    AnalyticOnNhd ℝ (rowOnGraph g c) g.domain := by
  intro z hz
  have hx := g.x_analytic z hz
  have hy := g.y_analytic z hz
  unfold rowOnGraph
  fun_prop

private theorem eliminant_zero_at_cancelling_shift {p : Coeff21} (g : PositiveGraph p)
    {c : Fin 4 → ℝ} (hc : ∀ j, 0 < c j) {z : ℝ} (hz : z ∈ g.domain) :
    let M := (projectedMatrix p 2).map (Polynomial.eval z)
    let t := -residual g z / rowOnGraph g c z
    segreEliminant (withThird M (fun j => M 2 j + t * c j)) = 0 := by
  dsimp only
  let M := (projectedMatrix p 2).map (Polynomial.eval z)
  let t := -residual g z / rowOnGraph g c z
  let x := g.x z
  let y := g.y z
  let V : Fin 4 → ℝ := ![1, x, y, x * y]
  have hV : M *ᵥ V = coord (f21 p (x, y, z)) := projectedMatrix_mulVec p 2 (x, y, z)
  apply segreEliminant_eq_zero_of_mulVec _ x y
  funext i
  have hxy := (g.positive_pair_iff z x y).mpr ⟨hz, rfl, rfl⟩
  fin_cases i
  · change (withThird M (fun j => M 2 j + t * c j) *ᵥ V) 0 = 0
    have h := (congrFun hV 0).trans hxy.2.2.2.1
    simpa [withThird, Matrix.mulVec, dotProduct] using h
  · change (withThird M (fun j => M 2 j + t * c j) *ᵥ V) 1 = 0
    have h := (congrFun hV 1).trans hxy.2.2.2.2
    simpa [withThird, Matrix.mulVec, dotProduct] using h
  · change (withThird M (fun j => M 2 j + t * c j) *ᵥ V) 2 = 0
    rw [show V = ![1, x, y, x * y] from rfl, lifted_third]
    have hf : M 2 0 + M 2 1 * x + M 2 2 * y + M 2 3 * (x * y) = residual g z := by
      simpa [V, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, StabilityCeilingResidual.residual,
        add_assoc, x, y]
        using congrFun hV 2
    have he : t * rowOnGraph g c z = -residual g z :=
      div_mul_cancel₀ _ (rowOnGraph_pos g hc hz).ne'
    have h : (fun j => M 2 j + t * c j) 0 + (fun j => M 2 j + t * c j) 1 * x +
        (fun j => M 2 j + t * c j) 2 * y + (fun j => M 2 j + t * c j) 3 * (x * y) =
        (M 2 0 + M 2 1 * x + M 2 2 * y + M 2 3 * (x * y)) + t * rowOnGraph g c z := by
      simp only [rowOnGraph, x, y]
      ring
    rw [h, hf, he, add_neg_cancel]

private theorem analytic_factor_of_graph {p : Coeff21} (g : PositiveGraph p)
    (hg : OrdConnected g.domain) (hnz : ∃ z ∈ g.domain, residual g z ≠ 0) :
    ∃ E : ℝ[X], E ≠ 0 ∧ E.natDegree ≤ 5 ∧
      ∃ u : ℝ → ℝ, AnalyticOnNhd ℝ u g.domain ∧ EqOn E.eval (residual g * u) g.domain := by
  obtain ⟨w, hw, hwg⟩ := hnz
  obtain ⟨c, hc, hE⟩ := exists_positive_projected_perturbation g hw
  let M := projectedMatrix p 2
  let Cc := fun j => C (c j)
  let P₀ := segreEliminant M
  let P₂ := segreEliminant (withThird M Cc)
  let P := segreEliminant (withThird M (fun j => M 2 j + Cc j))
  let P₁ := P - P₀ - P₂
  let d := rowOnGraph g c
  let t := fun z => -residual g z / d z
  have hd := rowOnGraph_analytic g c
  have hdn (z) (hz : z ∈ g.domain) : d z ≠ 0 := (rowOnGraph_pos g hc hz).ne'
  have ht : AnalyticOnNhd ℝ t g.domain := fun z hz =>
    ((residual_analytic g z hz).neg.div (hd z hz) (hdn z hz))
  have htw : t w ≠ 0 := div_ne_zero (neg_ne_zero.mpr hwg) (hdn w hw)
  have hPne : P ≠ 0 := by
    intro h
    apply hE
    have he := congrArg (Polynomial.eval w) h
    simpa [P, eval_segreEliminant, eval_withThird, Cc, M, Matrix.map_apply] using he
  have h₀ : P₀.natDegree ≤ 5 := projectedEliminant_natDegree_le p 2
  have h₂ : P₂.natDegree ≤ 5 := direction_eliminant_degree p c
  have h₁ : P₁.natDegree ≤ 5 :=
    natDegree_sub_le_of_le (natDegree_sub_le_of_le (shifted_eliminant_degree p c) h₀) h₂
  have heq (z) (hz : z ∈ g.domain) :
      P₀.eval z + t z * P₁.eval z + t z ^ 2 * P₂.eval z = 0 := by
    have htzero := eliminant_zero_at_cancelling_shift g hc hz
    change segreEliminant (withThird (M.map (Polynomial.eval z))
      (fun j => (M 2 j).eval z + t z * c j)) = 0 at htzero
    have h := congrArg (Polynomial.eval z) (eliminant_along_row M Cc (C (t z)))
    rw [show (segreEliminant (withThird M (fun j => M 2 j + C (t z) * Cc j))).eval z =
      segreEliminant (withThird (M.map (Polynomial.eval z))
        (fun j => (M 2 j).eval z + t z * c j)) from by
        simp [eval_segreEliminant, eval_withThird, Cc]] at h
    simpa only [P₀, P₁, P₂, P, eval_add, eval_sub, eval_mul, eval_pow, eval_C, htzero] using h.symm
  have cancel {F : ℝ → ℝ} (hF : AnalyticOnNhd ℝ F g.domain)
      (h : ∀ z ∈ g.domain, t z * F z = 0) : EqOn F 0 g.domain := by
    apply hF.eqOn_zero_of_preconnected_of_eventuallyEq_zero hg.isPreconnected hw
    have hnonzero : ∀ᶠ z in 𝓝 w, t z ≠ 0 := (ht w hw).continuousAt.eventually_ne htw
    filter_upwards [g.domain_open.mem_nhds hw, hnonzero] with z hz hz'
    exact (mul_eq_zero.mp (h z hz)).resolve_left hz'
  have hcombine : AnalyticOnNhd ℝ (fun z => P₁.eval z + t z * P₂.eval z) g.domain :=
    fun z hz => (eval_at_analytic P₁ z).add ((ht z hz).mul (eval_at_analytic P₂ z))
  have hcancel (z) (hz : z ∈ g.domain) (h : P₀ = 0) :
      P₁.eval z + t z * P₂.eval z = 0 := by
    apply cancel hcombine _ hz
    intro v hv
    have e := heq v hv
    rw [h, eval_zero, zero_add] at e
    nlinarith only [e]
  by_cases hP₀ : P₀ = 0
  · have hP₁ : P₁ ≠ 0 := by
      intro hP₁
      have hv (z) (hz : z ∈ g.domain) : t z * P₂.eval z = 0 := by
        simpa only [hP₁, eval_zero, zero_add] using hcancel z hz hP₀
      have hvanish := cancel (fun z _ => eval_at_analytic P₂ z) hv
      have hvanish' : ∀ᶠ z in 𝓝 w, P₂.eval z = 0 :=
        Filter.Eventually.mono (g.domain_open.mem_nhds hw) fun _ hz => hvanish hz
      have hp : AnalyticOnNhd ℝ P₂.eval univ := fun z _ => eval_at_analytic P₂ z
      have hall := hp.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (isPreconnected_univ : IsPreconnected (univ : Set ℝ)) (mem_univ w) hvanish'
      have hP₂ : P₂ = 0 := Polynomial.funext fun z => by
        simpa only [eval_zero, Pi.zero_apply] using hall (mem_univ z)
      exact hPne (by simpa only [P₁, hP₀, hP₂, sub_zero] using hP₁)
    refine ⟨P₁, hP₁, h₁, fun z => P₂.eval z / d z,
      fun z hz => (eval_at_analytic P₂ z).div (hd z hz) (hdn z hz), ?_⟩
    intro z hz
    have e := hcancel z hz hP₀
    dsimp only [t] at e
    change P₁.eval z = residual g z * (P₂.eval z / d z)
    suffices P₁.eval z = -((-residual g z / d z) * P₂.eval z) by
      rw [this]
      ring
    exact eq_neg_of_add_eq_zero_left e
  · refine ⟨P₀, hP₀, h₀, fun z => (P₁.eval z + t z * P₂.eval z) / d z,
      fun z hz => (hcombine z hz).div (hd z hz) (hdn z hz), ?_⟩
    intro z hz
    have e := heq z hz
    have h : P₀.eval z = -(t z * (P₁.eval z + t z * P₂.eval z)) := by nlinarith only [e]
    change P₀.eval z = residual g z * ((P₁.eval z + t z * P₂.eval z) / d z)
    calc
      P₀.eval z = -((-residual g z / d z) * (P₁.eval z + t z * P₂.eval z)) := h
      _ = _ := by ring

private theorem polynomial_order_eq_rootMultiplicity (E : ℝ[X]) (hE : E ≠ 0) (z : ℝ) :
    analyticOrderAt E.eval z = E.rootMultiplicity z := by
  obtain ⟨Q, hQ, hnot⟩ := E.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hE z
  apply (eval_at_analytic E z).analyticOrderAt_eq_natCast.mpr
  refine ⟨Q.eval, eval_at_analytic Q z, ?_, .of_forall fun w => ?_⟩
  · intro he
    exact hnot (dvd_iff_isRoot.mpr he)
  · conv_lhs => rw [hQ]
    simp [smul_eq_mul]

/-- For a connected graph with a nonzero residual, the complete finite set of
positive equilibrium projections has total analytic order at most five. The
polynomial used for the cap is allowed to be a coefficient of the shifted
eliminant when the unshifted eliminant vanishes identically. -/
theorem residual_weighted_roots_le_five {p : Coeff21} (g : PositiveGraph p)
    (hg : OrdConnected g.domain) (hnz : ∃ z ∈ g.domain, residual g z ≠ 0) :
    ∃ roots : Finset ℝ, (∀ z, z ∈ roots ↔ z ∈ g.domain ∧ residual g z = 0) ∧
      ∑ z ∈ roots, analyticOrderNatAt (residual g) z ≤ 5 := by
  classical
  obtain ⟨E, hE, hdeg, u, hu, he⟩ := analytic_factor_of_graph g hg hnz
  let roots := E.roots.toFinset.filter fun z => z ∈ g.domain ∧ residual g z = 0
  have hr : ∀ z, z ∈ roots ↔ z ∈ g.domain ∧ residual g z = 0 := by
    intro z
    change z ∈ E.roots.toFinset.filter _ ↔ _
    rw [Finset.mem_filter]
    refine ⟨And.right, fun hz => ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hE).mpr ?_),
      hz⟩⟩
    have h := he hz.1
    change E.eval z = residual g z * u z at h
    rw [hz.2, zero_mul] at h
    exact h
  refine ⟨roots, hr, ?_⟩
  calc
    ∑ z ∈ roots, analyticOrderNatAt (residual g) z ≤
        ∑ z ∈ roots, E.rootMultiplicity z := by
      apply Finset.sum_le_sum
      intro z hz
      have hz' := ((hr z).mp hz).1
      have hfin := residual_order_ne_top g hg hnz hz'
      have hfact : E.eval =ᶠ[𝓝 z] residual g * u :=
        Filter.Eventually.mono (g.domain_open.mem_nhds hz') fun _ hx => he hx
      have horder := analyticOrderAt_congr hfact
      have hmul := analyticOrderAt_smul (residual_analytic g z hz') (hu z hz')
      change analyticOrderAt (residual g * u) z = _ at hmul
      rw [polynomial_order_eq_rootMultiplicity E hE, hmul,
        ← Nat.cast_analyticOrderNatAt hfin] at horder
      exact_mod_cast (show (analyticOrderNatAt (residual g) z : ℕ∞) ≤ E.rootMultiplicity z from
        horder ▸ le_self_add)
    _ ≤ ∑ z ∈ E.roots.toFinset, E.roots.count z := by
      simp_rw [Polynomial.count_roots]
      exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = E.roots.card := Multiset.toFinset_sum_count_eq _
    _ ≤ E.natDegree := E.card_roots'
    _ ≤ 5 := hdeg

end ZeroOneCRNT.StabilityCeilingMultiplicity
