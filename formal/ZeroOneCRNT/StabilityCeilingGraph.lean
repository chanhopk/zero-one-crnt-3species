module

public import ZeroOneCRNT.StabilityCeilingFiber
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option linter.style.header false

/-! Positive reconstruction and graph domains for the first two equations. -/

@[expose] public section

namespace ZeroOneCRNT.StabilityCeilingGraph

open StabilityCeilingFiber

def positiveOnAxis (f : ℝ → ℝ) : Prop := ∀ z > 0, 0 < f z

theorem affine_zero_or_positive {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (fun z : ℝ => a + b * z) = 0 ∨ positiveOnAxis (fun z => a + b * z) := by
  rcases eq_or_lt_of_le ha with rfl | ha
  · rcases eq_or_lt_of_le hb with rfl | hb
    · left; funext z; simp
    · right; intro z hz; simpa using mul_pos hb hz
  · right; intro z hz; exact add_pos_of_pos_of_nonneg ha (mul_nonneg hb hz.le)

theorem mul_zero_or_positive {f g : ℝ → ℝ}
    (hf : f = 0 ∨ positiveOnAxis f) (hg : g = 0 ∨ positiveOnAxis g) :
    f * g = 0 ∨ positiveOnAxis (f * g) := by
  rcases hf with rfl | hf
  · simp
  rcases hg with rfl | hg
  · simp
  exact Or.inr fun z hz => mul_pos (hf z hz) (hg z hz)

theorem add_zero_or_positive {f g : ℝ → ℝ}
    (hf : f = 0 ∨ positiveOnAxis f) (hg : g = 0 ∨ positiveOnAxis g) :
    f + g = 0 ∨ positiveOnAxis (f + g) := by
  rcases hf with rfl | hf
  · simpa
  rcases hg with rfl | hg
  · simpa using Or.inr hf
  exact Or.inr fun z hz => add_pos (hf z hz) (hg z hz)

theorem K0_K2_zero_or_positive (p : Coeff21) :
    ((K0 ∘ ofCoeff21 p) = 0 ∨ positiveOnAxis (K0 ∘ ofCoeff21 p)) ∧
      ((K2 ∘ ofCoeff21 p) = 0 ∨ positiveOnAxis (K2 ∘ ofCoeff21 p)) := by
  have h (i : Species) (j k : Fin 7) := affine_zero_or_positive
    (p.nonneg i (rowReactant i j)) (p.nonneg i (rowReactant i k))
  have hc (i : Species) : (fun _ : ℝ => row p i 5) = 0 ∨ positiveOnAxis (fun _ => row p i 5) := by
    simpa only [zero_mul, add_zero] using affine_zero_or_positive
      (a := row p i 5) (p.nonneg i (rowReactant i 5)) (b := 0) (by simp)
  constructor
  · change _ ∨ positiveOnAxis ((fun z => row p 1 0 + row p 1 2 * z) *
      (fun z => row p 0 4 + row p 0 6 * z) + (fun z => row p 1 1 + row p 1 3 * z) *
        (fun z => row p 0 0 + row p 0 2 * z))
    exact add_zero_or_positive (mul_zero_or_positive (h 1 0 2) (h 0 4 6))
      (mul_zero_or_positive (h 1 1 3) (h 0 0 2))
  · exact add_zero_or_positive (mul_zero_or_positive (hc 0) (h 1 4 6))
      (mul_zero_or_positive (hc 1) (h 0 1 3))

/-- Graph data for a fixed species order. The graph describes every positive
pair solving the first two physical equations. Its block determinant is positive. -/
structure PositiveGraph (p : Coeff21) where
  domain : Set ℝ
  x : ℝ → ℝ
  y : ℝ → ℝ
  domain_open : IsOpen domain
  positive_of_mem : ∀ z ∈ domain, 0 < z ∧ 0 < x z ∧ 0 < y z
  x_analytic : AnalyticOnNhd ℝ x domain
  y_analytic : AnalyticOnNhd ℝ y domain
  positive_pair_iff : ∀ z u v, (0 < z ∧ 0 < u ∧ 0 < v ∧
    coord (f21 p (u, v, z)) 0 = 0 ∧ coord (f21 p (u, v, z)) 1 = 0) ↔
      z ∈ domain ∧ u = x z ∧ v = y z
  block_det_pos : ∀ z ∈ domain,
    0 < ((J21 p (x z, y z, z)).submatrix (Fin.castSucc : Fin 2 → Species) Fin.castSucc).det

/-- The square root is real analytic at each strictly positive input. -/
private theorem analyticAt_sqrt_of_pos {z : ℝ} (hz : 0 < z) : AnalyticAt ℝ Real.sqrt z := by
  have ha : AnalyticAt ℝ (fun t => Real.exp (Real.log t * (1 / 2 : ℝ))) z :=
    ((analyticAt_log hz).mul analyticAt_const).rexp'
  apply ha.congr
  filter_upwards [Ioi_mem_nhds hz] with t ht
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos ht]

private theorem analytic_K0 (p : Coeff21) (z : ℝ) : AnalyticAt ℝ (K0 ∘ ofCoeff21 p) z := by
  simp only [Function.comp_def, K0, ofCoeff21]
  fun_prop

private theorem analytic_K2 (p : Coeff21) (z : ℝ) : AnalyticAt ℝ (K2 ∘ ofCoeff21 p) z := by
  simp only [Function.comp_def, K2, ofCoeff21]
  fun_prop

private theorem analytic_H (p : Coeff21) (z : ℝ) : AnalyticAt ℝ (H ∘ ofCoeff21 p) z := by
  simp only [Function.comp_def, H, ofCoeff21]
  fun_prop

private noncomputable def graphOfRoot (p : Coeff21) (I : Set ℝ) (Y : ℝ → ℝ)
    (ho : IsOpen I) (hI : ∀ z ∈ I, 0 < z) (hY : AnalyticOnNhd ℝ Y I)
    (hN : ∀ y z, 0 < y → 0 < z → 0 < N1 p y z)
    (hD : ∀ y z, 0 < y → 0 < z → 0 < D1 p y z)
    (hroot : ∀ z y, 0 < z →
      ((0 < y ∧ clearedSecond (ofCoeff21 p z) y = 0) ↔ z ∈ I ∧ y = Y z))
    (hK : ∀ z ∈ I, 0 ≤ K0 (ofCoeff21 p z) ∧ 0 ≤ K2 (ofCoeff21 p z) ∧
      (0 < K0 (ofCoeff21 p z) ∨ 0 < K2 (ofCoeff21 p z))) : PositiveGraph p := by
  let X := fun z => solveX p (Y z) z
  have hYpos z (hz : z ∈ I) : 0 < Y z := ((hroot z (Y z) (hI z hz)).mpr ⟨hz, rfl⟩).1
  refine ⟨I, X, Y, ho, ?_, ?_, hY, ?_, ?_⟩
  · intro z hz
    have hy := hYpos z hz
    exact ⟨hI z hz, div_pos (hN _ _ hy (hI z hz)) (hD _ _ hy (hI z hz)), hy⟩
  · intro z hz
    have ha := hY z hz
    have hn : AnalyticAt ℝ (fun t => N1 p (Y t) t) z := by
      unfold N1 numeratorPoly Bilinear.eval
      fun_prop
    have hd : AnalyticAt ℝ (fun t => D1 p (Y t) t) z := by
      unfold D1 denominatorPoly Bilinear.eval
      fun_prop
    exact hn.div hd (hD _ _ (hYpos z hz) (hI z hz)).ne'
  · intro z u v
    constructor
    · rintro ⟨hz, hu, hv, h₁, h₂⟩
      have hsol := (positive_zeros_iff (ofCoeff21 p z) hv
        ((xNumerator_ofCoeff21 p v z).symm ▸ hN v z hv hz)
        ((xDenominator_ofCoeff21 p v z).symm ▸ hD v z hv hz)).mp
        ⟨hu, hv, (first_ofCoeff21 p u v z).trans h₁, (second_ofCoeff21 p u v z).trans h₂⟩
      obtain ⟨hmem, rfl⟩ := (hroot z v hz).mp ⟨hv, hsol.2⟩
      rw [xNumerator_ofCoeff21, xDenominator_ofCoeff21] at hsol
      exact ⟨hmem, hsol.1, rfl⟩
    · rintro ⟨hz, rfl, rfl⟩
      have hs := (hroot z (Y z) (hI z hz)).mpr ⟨hz, rfl⟩
      have he : X z = xNumerator (ofCoeff21 p z) (Y z) / xDenominator (ofCoeff21 p z) (Y z) := by
        simp only [X, solveX, xNumerator_ofCoeff21, xDenominator_ofCoeff21]
      have hf := (positive_zeros_iff (ofCoeff21 p z) hs.1
        ((xNumerator_ofCoeff21 p (Y z) z).symm ▸ hN _ _ hs.1 (hI z hz))
        ((xDenominator_ofCoeff21 p (Y z) z).symm ▸ hD _ _ hs.1 (hI z hz))).mpr ⟨he, hs.2⟩
      exact ⟨hI z hz, hf.1, hf.2.1, (first_ofCoeff21 p _ _ _).symm.trans hf.2.2.1,
        (second_ofCoeff21 p _ _ _).symm.trans hf.2.2.2⟩
  · intro z hz
    have hs := (hroot z (Y z) (hI z hz)).mpr ⟨hz, rfl⟩
    have he : X z = xNumerator (ofCoeff21 p z) (Y z) / xDenominator (ofCoeff21 p z) (Y z) := by
      simp only [X, solveX, xNumerator_ofCoeff21, xDenominator_ofCoeff21]
    have hf := (positive_zeros_iff (ofCoeff21 p z) hs.1
      ((xNumerator_ofCoeff21 p (Y z) z).symm ▸ hN _ _ hs.1 (hI z hz))
      ((xDenominator_ofCoeff21 p (Y z) z).symm ▸ hD _ _ hs.1 (hI z hz))).mpr ⟨he, hs.2⟩
    rw [xyJacobian_ofCoeff21]
    exact det_xyJacobian_pos_of_common_zero _ (hK z hz).1 (hK z hz).2.1 (hK z hz).2.2
      hs.1 hf.2.2.1 hf.2.2.2

/-- With both quadratic edge coefficients positive the graph covers the positive axis. -/
theorem exists_graph_full_axis (p : Coeff21)
    (hN : ∀ y z, 0 < y → 0 < z → 0 < N1 p y z)
    (hD : ∀ y z, 0 < y → 0 < z → 0 < D1 p y z)
    (h₀ : positiveOnAxis (K0 ∘ ofCoeff21 p)) (h₂ : positiveOnAxis (K2 ∘ ofCoeff21 p)) :
    ∃ g : PositiveGraph p, g.domain = Set.Ioi 0 := by
  let I : Set ℝ := Set.Ioi 0
  let disc := fun z => H (ofCoeff21 p z) ^ 2 + 4 * K0 (ofCoeff21 p z) * K2 (ofCoeff21 p z)
  let Y := fun z => (H (ofCoeff21 p z) + Real.sqrt (disc z)) / (2 * K2 (ofCoeff21 p z))
  have hY : AnalyticOnNhd ℝ Y I := by
    intro z hz
    have hp : 0 < z := hz
    have ha := analytic_H p z
    have hfour : AnalyticAt ℝ (fun _ : ℝ => (4 : ℝ)) z := analyticAt_const
    have hδ : AnalyticAt ℝ disc z :=
      (ha.pow 2).add ((hfour.mul (analytic_K0 p z)).mul (analytic_K2 p z))
    have hpos : 0 < disc z := add_pos_of_nonneg_of_pos (sq_nonneg _)
      (mul_pos (mul_pos (by norm_num) (h₀ z hp)) (h₂ z hp))
    exact (ha.add ((analyticAt_sqrt_of_pos hpos).comp hδ)).div
      (analyticAt_const.mul (analytic_K2 p z))
      (mul_pos (by norm_num : (0 : ℝ) < 2) (h₂ z hp)).ne'
  refine ⟨graphOfRoot p I Y isOpen_Ioi (fun _ hz => hz) hY hN hD (fun z y hz => ?_)
    (fun z hz => ⟨(h₀ z hz).le, (h₂ z hz).le, Or.inl (h₀ z hz)⟩), rfl⟩
  simpa [clearedSecond, I, hz, Y, disc] using positive_root_iff_of_pos (y := y) (h₀ z hz) (h₂ z hz)

/-- When `K₀` vanishes the positive graph domain is the positive superlevel set of `H`. -/
theorem exists_graph_of_K0_zero (p : Coeff21)
    (hN : ∀ y z, 0 < y → 0 < z → 0 < N1 p y z)
    (hD : ∀ y z, 0 < y → 0 < z → 0 < D1 p y z)
    (h₀ : (K0 ∘ ofCoeff21 p) = 0) (h₂ : positiveOnAxis (K2 ∘ ofCoeff21 p)) :
    ∃ g : PositiveGraph p, g.domain = {z | 0 < z ∧ 0 < H (ofCoeff21 p z)} := by
  let I := {z | 0 < z ∧ 0 < H (ofCoeff21 p z)}
  let Y := fun z => H (ofCoeff21 p z) / K2 (ofCoeff21 p z)
  have hk₀ (z : ℝ) : K0 (ofCoeff21 p z) = 0 := congrFun h₀ z
  have hc : Continuous (H ∘ ofCoeff21 p) :=
    continuous_iff_continuousAt.mpr fun z => (analytic_H p z).continuousAt
  have ho : IsOpen I := isOpen_Ioi.inter (isOpen_lt continuous_const hc)
  have hY : AnalyticOnNhd ℝ Y I := fun z hz =>
    (analytic_H p z).div (analytic_K2 p z) (h₂ z hz.1).ne'
  refine ⟨graphOfRoot p I Y ho (fun _ hz => hz.1) hY hN hD (fun z y hz => ?_)
    (fun z hz => ⟨(hk₀ z).ge, (h₂ z hz.1).le, Or.inr (h₂ z hz.1)⟩), rfl⟩
  simpa [clearedSecond, hk₀, I, hz, Y] using positive_root_iff_of_K0_zero (y := y) (h₂ z hz)

/-- When `K₂` vanishes the positive graph domain is the negative sublevel set of `H`. -/
theorem exists_graph_of_K2_zero (p : Coeff21)
    (hN : ∀ y z, 0 < y → 0 < z → 0 < N1 p y z)
    (hD : ∀ y z, 0 < y → 0 < z → 0 < D1 p y z)
    (h₀ : positiveOnAxis (K0 ∘ ofCoeff21 p)) (h₂ : (K2 ∘ ofCoeff21 p) = 0) :
    ∃ g : PositiveGraph p, g.domain = {z | 0 < z ∧ H (ofCoeff21 p z) < 0} := by
  let I := {z | 0 < z ∧ H (ofCoeff21 p z) < 0}
  let Y := fun z => -K0 (ofCoeff21 p z) / H (ofCoeff21 p z)
  have hk₂ (z : ℝ) : K2 (ofCoeff21 p z) = 0 := congrFun h₂ z
  have hc : Continuous (H ∘ ofCoeff21 p) :=
    continuous_iff_continuousAt.mpr fun z => (analytic_H p z).continuousAt
  have ho : IsOpen I := isOpen_Ioi.inter (isOpen_lt hc continuous_const)
  have hY : AnalyticOnNhd ℝ Y I := fun z hz =>
    (analytic_K0 p z).neg.div (analytic_H p z) hz.2.ne
  refine ⟨graphOfRoot p I Y ho (fun _ hz => hz.1) hY hN hD (fun z y hz => ?_)
    (fun z hz => ⟨(h₀ z hz.1).le, (hk₂ z).ge, Or.inl (h₀ z hz.1)⟩), rfl⟩
  simpa [clearedSecond, hk₂, I, hz, Y] using positive_root_iff_of_K2_zero (y := y) (h₀ z hz)

/-- Continuity forces the signs on each zero-free interval to agree. Applied
between consecutive zeros, this glues the right sign of one to the left sign
of the next, including when one or both roots are even-order. -/
theorem zero_free_interval_sign {g : ℝ → ℝ} {l a b r : ℝ}
    (hl : l < a) (hr : b < r) (hab : a ≤ b)
    (hc : ContinuousOn g (Set.Icc a b)) (hn : ∀ t ∈ Set.Ioo l r, g t ≠ 0) :
    (0 < g a ↔ 0 < g b) := by
  have hz {t : ℝ} (ht : t ∈ Set.Icc a b) : g t ≠ 0 :=
    hn t ⟨hl.trans_le ht.1, ht.2.trans_lt hr⟩
  constructor
  · intro ha
    by_contra! hnb
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc' hab hc
      (show 0 ∈ Set.Icc (g b) (g a) from ⟨hnb, ha.le⟩)
    exact hz ht he
  · intro hb
    by_contra! hna
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc hab hc
      (show 0 ∈ Set.Icc (g a) (g b) from ⟨hna, hb.le⟩)
    exact hz ht he

end ZeroOneCRNT.StabilityCeilingGraph
