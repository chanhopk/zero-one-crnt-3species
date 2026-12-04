module

public import ZeroOneCRNT.LowMixedDegreeFacts
public import ZeroOneCRNT.SpeciesRelabeling
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Topology.Instances.Matrix

set_option linter.style.header false

/-! Conditional proof of the low-cross-production upper bound in Theorem 1.4.

The positive-box and exterior-zero arguments precede regularization and
transport to the physical mass-action coordinates.
-/

@[expose] public section

namespace ZeroOneCRNT.LowMixed

open scoped BigOperators ContDiff

/-- Row data in the manuscript display `eq:lowmixed`, with the cross-production term in row 3. -/
structure Coeff where
  A : Vec
  D : Vec
  P : Species → Vec
  K : Species → Vec
  μ : ℝ

def Nonnegative (c : Coeff) : Prop :=
  0 ≤ c.μ ∧ (∀ i, 0 ≤ c.A i) ∧ (∀ i, 0 ≤ c.D i) ∧
    (∀ i j, i ≠ j → 0 ≤ c.P i j) ∧ (∀ i j, i ≠ j → 0 ≤ c.K i j)

def Strict (c : Coeff) : Prop :=
  0 ≤ c.μ ∧ (∀ i, 0 < c.A i) ∧ (∀ i, 0 < c.D i) ∧
    (∀ i j, i ≠ j → 0 < c.P i j) ∧ (∀ i j, i ≠ j → 0 < c.K i j)

def cross (c : Coeff) (u : Vec) (i : Species) : ℝ :=
  if i = 2 then c.μ * u 0 * u 1 else 0

def field (c : Coeff) (u : Vec) : Vec := fun i =>
  c.A i - c.D i * u i +
    ∑ j ∈ Finset.univ.erase i, (c.P i j - c.K i j * u i) * u j
    + cross c u i

def Positive (u : Vec) : Prop := ∀ i, 0 < u i

def Torus (u : Vec) : Prop := ∀ i, u i ≠ 0

def RegularData (c : Coeff) : Prop :=
  ∀ u, field c u = 0 → Torus u ∧ detAt (field c) u ≠ 0

def ClosedBox (R : Vec) : Set Vec := {u | ∀ i, 0 ≤ u i ∧ u i ≤ R i}

def OpenBox (R : Vec) : Set Vec := {u | ∀ i, 0 < u i ∧ u i < R i}

def Inward (R : Vec) (F : Vec → Vec) : Prop :=
  ∀ u ∈ ClosedBox R, ∀ i,
    (u i = 0 → 0 < F u i) ∧ (u i = R i → F u i < 0)

theorem field_smooth (c : Coeff) : ContDiff ℝ ⊤ (field c) := by
  apply contDiff_pi.mpr
  intro i
  unfold field cross
  refine ((contDiff_const.sub (contDiff_const.mul
    (contDiff_apply ℝ (fun _ : Species => ℝ) i))).add ?_).add ?_
  · apply ContDiff.sum
    intro j _
    exact (contDiff_const.sub (contDiff_const.mul
      (contDiff_apply ℝ (fun _ : Species => ℝ) i))).mul
      (contDiff_apply ℝ (fun _ : Species => ℝ) j)
  · split
    · exact (contDiff_const.mul (contDiff_apply ℝ (fun _ : Species => ℝ) 0)).mul
        (contDiff_apply ℝ (fun _ : Species => ℝ) 1)
    · exact contDiff_const

private theorem neg_unmixed (c : Coeff) (hc : Strict c) (u : Vec) (i : Species)
    (hcross : cross c u i = 0) (hu : ∀ j, 0 ≤ u j)
    (hA : c.A i / c.D i < u i)
    (hP : ∀ j, j ≠ i → c.P i j / c.K i j < u i) :
    field c u i < 0 := by
  have hself := (div_lt_iff₀ (hc.2.2.1 i)).mp hA
  have hsum :
      ∑ j ∈ Finset.univ.erase i, (c.P i j - c.K i j * u i) * u j ≤ 0 := by
    apply Finset.sum_nonpos
    intro j hj
    have hji := (Finset.mem_erase.mp hj).1
    have hlt := (div_lt_iff₀ (hc.2.2.2.2 i j hji.symm)).mp (hP j hji)
    exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (hu j)
  unfold field
  rw [hcross]
  nlinarith

theorem positive_box (c : Coeff) (hc : Strict c) :
    ∃ R : Vec, Positive R ∧ Inward R (field c) ∧
      (∀ u, Positive u → field c u = 0 → u ∈ OpenBox R) := by
  let B := 1 + ∑ i : Species, |c.A i / c.D i|
    + ∑ i : Species, ∑ j : Species, |c.P i j / c.K i j|
  have hA (i : Species) : c.A i / c.D i < B := by
    have h₁ := Finset.single_le_sum (f := fun j : Species => |c.A j / c.D j|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    have h₂ : 0 ≤ ∑ i : Species, ∑ j : Species, |c.P i j / c.K i j| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    dsimp [B]
    linarith [le_abs_self (c.A i / c.D i)]
  have hP (i j : Species) : c.P i j / c.K i j < B := by
    have h₁ := Finset.single_le_sum (f := fun k : Species => |c.P i k / c.K i k|)
      (fun k _ => abs_nonneg _) (Finset.mem_univ j)
    have h₂ := Finset.single_le_sum
      (f := fun k : Species => ∑ l : Species, |c.P k l / c.K k l|)
      (fun k _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have h₃ : 0 ≤ ∑ i : Species, |c.A i / c.D i| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    dsimp [B]
    linarith [le_abs_self (c.P i j / c.K i j)]
  have hB : 0 < B :=
    (div_pos (hc.2.1 0) (hc.2.2.1 0)).trans (hA 0)
  let N := c.A 2 + c.P 2 0 * B + c.P 2 1 * B + c.μ * B * B
  let C := 1 + N / c.D 2
  let R : Vec := ![B, B, C]
  have hN : 0 < N := by
    dsimp [N]
    have hp0 := hc.2.2.2.1 2 0 (by decide)
    have hp1 := hc.2.2.2.1 2 1 (by decide)
    linarith [hc.2.1 2, mul_pos hp0 hB, mul_pos hp1 hB,
      mul_nonneg (mul_nonneg hc.1 hB.le) hB.le]
  have hC : 0 < C := by
    dsimp [C]
    linarith [div_pos hN (hc.2.2.1 2)]
  have last (u : Vec) (hu : ∀ i, 0 ≤ u i) (h0 : u 0 ≤ B) (h1 : u 1 ≤ B)
      (h2 : C ≤ u 2) : field c u 2 < 0 := by
    have hlt : N < c.D 2 * u 2 := by
      have hd : N / c.D 2 < u 2 := by dsimp [C] at h2; linarith
      simpa [mul_comm] using (div_lt_iff₀ (hc.2.2.1 2)).mp hd
    have hpa := mul_le_mul_of_nonneg_left h0 (hc.2.2.2.1 2 0 (by decide)).le
    have hpb := mul_le_mul_of_nonneg_left h1 (hc.2.2.2.1 2 1 (by decide)).le
    have hm := mul_le_mul_of_nonneg_left (mul_le_mul h0 h1 (hu 1) hB.le) hc.1
    have hka := mul_nonneg (mul_nonneg (hc.2.2.2.2 2 0 (by decide)).le (hu 2)) (hu 0)
    have hkb := mul_nonneg (mul_nonneg (hc.2.2.2.2 2 1 (by decide)).le (hu 2)) (hu 1)
    have he : (Finset.univ.erase (2 : Species)) = {0, 1} := by decide
    simp only [field, cross, ite_true, eq_self, he, Finset.sum_pair (by decide : (0 : Species) ≠ 1)]
    dsimp [N] at hlt
    have hmix : c.μ * u 0 * u 1 ≤ c.μ * B * B := by simpa [mul_assoc] using hm
    linarith only [hlt, hpa, hpb, hka, hkb, hmix]
  have first (u : Vec) (hu : ∀ i, 0 ≤ u i) (i : Species) (hi : i ≠ 2)
      (hBi : B ≤ u i) : field c u i < 0 :=
    neg_unmixed c hc u i (ite_eq_right hi) hu ((hA i).trans_le hBi)
      (fun j _ => (hP i j).trans_le hBi)
  refine ⟨R, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> assumption
  · intro u hu i
    have nonnegative : ∀ j, 0 ≤ u j := fun j => (hu j).1
    constructor
    · intro hi
      have hsum : 0 ≤ ∑ j ∈ Finset.univ.erase i, (c.P i j - c.K i j * u i) * u j := by
        apply Finset.sum_nonneg
        intro j hj
        rw [hi, mul_zero, sub_zero]
        exact mul_nonneg (hc.2.2.2.1 i j (Finset.mem_erase.mp hj).1.symm).le (nonnegative j)
      have hm : 0 ≤ cross c u i := by
        unfold cross
        split
        · exact mul_nonneg (mul_nonneg hc.1 (nonnegative 0)) (nonnegative 1)
        · exact le_rfl
      have hself : c.D i * u i = 0 := by rw [hi, mul_zero]
      unfold field
      rw [hself, sub_zero]
      linarith [hc.2.1 i]
    · intro hi
      fin_cases i
      · exact first u nonnegative 0 (by decide) hi.ge
      · exact first u nonnegative 1 (by decide) hi.ge
      · exact last u nonnegative (hu 0).2 (hu 1).2 hi.ge
  · intro u hu hz
    have nonnegative : ∀ j, 0 ≤ u j := fun j => (hu j).le
    have hzero (i : Species) : field c u i = 0 := congrFun hz i
    have h0 : u 0 < B := lt_of_not_ge fun h =>
      (first u nonnegative 0 (by decide) h).ne (hzero 0)
    have h1 : u 1 < B := lt_of_not_ge fun h =>
      (first u nonnegative 1 (by decide) h).ne (hzero 1)
    have h2 : u 2 < C := lt_of_not_ge fun h =>
      (last u nonnegative h0.le h1.le h).ne (hzero 2)
    intro i
    refine ⟨hu i, ?_⟩
    fin_cases i <;> assumption

theorem openBox_open (R : Vec) : IsOpen (OpenBox R) := by
  have e : OpenBox R = ⋂ i : Species, (fun u : Vec => u i) ⁻¹' Set.Ioo 0 (R i) := by
    ext u
    simp [OpenBox]
  rw [e]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (continuous_apply i)

theorem closedBox_compact (R : Vec) : IsCompact (ClosedBox R) := by
  have e : ClosedBox R = Set.Icc (0 : Vec) R := by
    ext u
    exact forall_and
  rw [e]
  exact isCompact_Icc

theorem openBox_closure_subset (R : Vec) : closure (OpenBox R) ⊆ ClosedBox R := by
  apply closure_minimal _ (closedBox_compact R).isClosed
  intro u hu i
  exact ⟨(hu i).1.le, (hu i).2.le⟩

theorem openBox_closure_compact (R : Vec) : IsCompact (closure (OpenBox R)) :=
  (closedBox_compact R).of_isClosed_subset isClosed_closure (openBox_closure_subset R)

theorem frontier_face {R u : Vec} (hu : u ∈ frontier (OpenBox R)) :
    u ∈ ClosedBox R ∧ ∃ i, u i = 0 ∨ u i = R i := by
  obtain ⟨hc, hn⟩ := hu
  rw [(openBox_open R).interior_eq] at hn
  have hb := openBox_closure_subset R hc
  refine ⟨hb, ?_⟩
  by_contra! h
  exact hn (fun i => ⟨lt_of_le_of_ne (hb i).1 (h i).1.symm, lt_of_le_of_ne (hb i).2 (h i).2⟩)

theorem boundary_nonzero {R : Vec} {F : Vec → Vec} (h : Inward R F) :
    ∀ u ∈ frontier (OpenBox R), F u ≠ 0 := by
  rintro u hu e
  obtain ⟨hc, i, hi | hi⟩ := frontier_face hu
  · have hs := (h u hc i).1 hi
    rw [e, Pi.zero_apply] at hs
    exact (lt_irrefl _ hs)
  · have hs := (h u hc i).2 hi
    rw [e, Pi.zero_apply] at hs
    exact (lt_irrefl _ hs)

noncomputable def midpoint (R : Vec) : Vec := fun i => R i / 2

noncomputable def centeredReflection (R : Vec) : Vec → Vec := (fun _ => midpoint R) - id

theorem centeredReflection_inward {R : Vec} (hR : Positive R) :
    Inward R (centeredReflection R) := by
  intro u _ i
  change (u i = 0 → 0 < R i / 2 - u i) ∧ (u i = R i → R i / 2 - u i < 0)
  constructor <;> intro h <;> rw [h] <;> linarith [hR i]

private theorem centeredReflection_deriv (R u : Vec) :
    HasFDerivAt (centeredReflection R) (-(ContinuousLinearMap.id ℝ Vec)) u := by
  simpa only [centeredReflection, zero_sub] using
    (hasFDerivAt_const (midpoint R) u).sub (hasFDerivAt_id u)

theorem centeredReflection_det (R u : Vec) : detAt (centeredReflection R) u = -1 := by
  have e : jac (centeredReflection R) u = -(1 : Matrix Species Species ℝ) := by
    ext i j
    simp [jac, (centeredReflection_deriv R u).fderiv, Pi.single_apply, Matrix.one_apply]
  norm_num [detAt, e, Matrix.det_neg, Fintype.card_fin]

/-- Inward face signs imply degree minus one on the positive box. -/
theorem degree_inward (D : DegreeFacts) {R : Vec} (hR : Positive R)
    {F : Vec → Vec} (hF : Continuous F) (h : Inward R F) :
    D.degree F (OpenBox R) = -1 := by
  classical
  let G := centeredReflection R
  let H : ℝ × Vec → Vec := fun tu => (1 - tu.1) • F tu.2 + tu.1 • G tu.2
  have g_smooth : ContDiff ℝ 1 G := by
    change ContDiff ℝ 1 ((fun _ : Vec => midpoint R) - id)
    exact contDiff_const.sub contDiff_id
  have g_inward := centeredReflection_inward hR
  have hH : Continuous H := by
    exact ((continuous_const.sub continuous_fst).smul (hF.comp continuous_snd)).add
      (continuous_fst.smul (g_smooth.continuous.comp continuous_snd))
  have h_inward (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : Inward R (fun u => H (t, u)) := by
    intro u hu i
    obtain ⟨hl, hh⟩ := h u hu i
    obtain ⟨gl, gh⟩ := g_inward u hu i
    change (u i = 0 → 0 < (1 - t) * F u i + t * G u i) ∧
      (u i = R i → (1 - t) * F u i + t * G u i < 0)
    constructor
    · intro e
      have hl' := hl e
      have gl' := gl e
      obtain ht0 | ht0 := eq_or_lt_of_le ht.1
      · simpa [← ht0] using hl'
      · exact add_pos_of_nonneg_of_pos
          (mul_nonneg (sub_nonneg.mpr ht.2) hl'.le) (mul_pos ht0 gl')
    · intro e
      have hh' := hh e
      have gh' := gh e
      obtain ht0 | ht0 := eq_or_lt_of_le ht.1
      · simpa [← ht0] using hh'
      · exact add_neg_of_nonpos_of_neg
          (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) hh'.le)
          (mul_neg_of_pos_of_neg ht0 gh')
  have degEq := D.homotopy (OpenBox R) H (openBox_open R) (openBox_closure_compact R)
    hH (fun t ht => boundary_nonzero (h_inward t ht))
  have hp : midpoint R ∈ OpenBox R := by
    intro i
    change 0 < R i / 2 ∧ R i / 2 < R i
    constructor <;> linarith [hR i]
  have hzero (u : Vec) : u ∈ ({midpoint R} : Finset Vec) ↔ u ∈ OpenBox R ∧ G u = 0 := by
    rw [Finset.mem_singleton]
    change u = midpoint R ↔ u ∈ OpenBox R ∧ midpoint R - u = 0
    simp only [sub_eq_zero]
    aesop
  have hG := D.regular_sum (OpenBox R) G {midpoint R} (openBox_open R)
    (openBox_closure_compact R) g_smooth (boundary_nonzero g_inward) hzero
    (fun u _ => by
      change detAt (centeredReflection R) u ≠ 0
      simp [centeredReflection_det])
  have hsign : index G (midpoint R) = -1 := by
    change index (centeredReflection R) (midpoint R) = _
    simp [index, centeredReflection_det]
  have hF' : D.degree F (OpenBox R) = D.degree G (OpenBox R) := by
    simpa [H] using degEq
  rw [hF', hG, Finset.sum_singleton, hsign]

theorem card_signs {roots : Finset Vec} {F : Vec → Vec}
    (hsum : ∑ u ∈ roots, index F u = -1) :
    roots.card = 2 * (roots.filter fun u => detAt F u < 0).card - 1 ∧
    0 < (roots.filter fun u => detAt F u < 0).card := by
  classical
  have hp (u : Vec) : index F u = 1 - (if detAt F u < 0 then 2 else 0 : ℤ) := by
    by_cases h : detAt F u < 0 <;> simp [index, h]
  have htwice : (∑ u ∈ roots, if detAt F u < 0 then 2 else 0 : ℤ) =
      2 * ((roots.filter fun u => detAt F u < 0).card : ℤ) := by
    rw [← Finset.sum_filter]
    simp [mul_comm]
  simp only [hp, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, htwice] at hsum
  omega

private noncomputable def mobius (a b d e v : ℝ) : ℝ := (a + b * v) / (d + e * v)

noncomputable def positiveQuadraticRoot (H B C : ℝ) : ℝ :=
  (Real.sqrt (B ^ 2 + 4 * H * C) - B) / (2 * H)

private theorem positiveQuadraticRoot_spec {H B C : ℝ} (hH : 0 < H) (hC : 0 < C) :
    let v := positiveQuadraticRoot H B C
    0 < v ∧ H * v ^ 2 + B * v - C = 0 := by
  have hdisc : 0 < B ^ 2 + 4 * H * C := by positivity
  have hsq := Real.sq_sqrt hdisc.le
  have hpos := Real.sqrt_nonneg (B ^ 2 + 4 * H * C)
  have hs : B < Real.sqrt (B ^ 2 + 4 * H * C) := by
    by_contra! h
    have hsquare := mul_le_mul h h hpos (hpos.trans h)
    nlinarith [mul_pos hH hC]
  dsimp [positiveQuadraticRoot]
  refine ⟨div_pos (sub_pos.mpr hs) (by positivity), ?_⟩
  generalize Real.sqrt (B ^ 2 + 4 * H * C) = q at hsq ⊢
  field_simp
  linear_combination hsq

private theorem positiveQuadraticRoot_unique {H B C v w : ℝ}
    (hH : 0 < H) (hC : 0 < C) (hv : 0 < v) (hw : 0 < w)
    (ev : H * v ^ 2 + B * v - C = 0) (ew : H * w ^ 2 + B * w - C = 0) :
    v = w := by
  have e : (v - w) * (H * (v + w) + B) = 0 := by linear_combination ev - ew
  rcases mul_eq_zero.mp e with h | h
  · exact sub_eq_zero.mp h
  · have hp : 0 < H * w * v := by positivity
    have e' : H * w * v + C = 0 := by linear_combination v * h - ev
    linarith

private noncomputable def pairValues (a b d e a' b' d' e' : ℝ) : ℝ × ℝ :=
  let C := a' * d + b' * a
  let E := a' * e + b' * b
  let F := d' * d + e' * a
  let H := d' * e + e' * b
  let v := positiveQuadraticRoot H (F - E) C
  (v, mobius a b d e v)

/-- Composition of two positive fractional-linear equations reduces to a quadratic
with one simple positive root. The formulas are valid for either sign of its linear
coefficient. -/
private theorem positive_pair {a b d e a' b' d' e' : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (he : 0 < e)
    (ha' : 0 < a') (hb' : 0 < b') (hd' : 0 < d') (he' : 0 < e') :
    let q := pairValues a b d e a' b' d' e'
    (0 < q.1 ∧ 0 < q.2 ∧ q.2 = mobius a b d e q.1 ∧ q.1 = mobius a' b' d' e' q.2) ∧
    (∀ x y, 0 < x → 0 < y → y = mobius a b d e x → x = mobius a' b' d' e' y →
      (x,y) = q) := by
  let C := a' * d + b' * a
  let E := a' * e + b' * b
  let F := d' * d + e' * a
  let H := d' * e + e' * b
  let v := positiveQuadraticRoot H (F - E) C
  let w := mobius a b d e v
  have hH : 0 < H := by dsimp [H]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hvq := positiveQuadraticRoot_spec (B := F - E) hH hC
  have hv : 0 < v := hvq.1
  have hw : 0 < w := by dsimp [w, mobius]; positivity
  have eq_quad {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (ey : y = mobius a b d e x) :
      x = mobius a' b' d' e' y ↔ H * x ^ 2 + (F - E) * x - C = 0 := by
    have dh : 0 < d + e * x := by positivity
    have dh' : 0 < d' + e' * y := by positivity
    constructor
    · intro ex
      have y_mul := (eq_div_iff dh.ne').mp ey
      have x_mul := (eq_div_iff dh'.ne').mp ex
      dsimp [H,F,E,C]
      linear_combination (d + e*x) * x_mul + (b' - e'*x) * y_mul
    · intro q
      have y_mul := (eq_div_iff dh.ne').mp ey
      apply (eq_div_iff dh'.ne').mpr
      apply (mul_left_cancel₀ dh.ne')
      dsimp [H,F,E,C] at q
      linear_combination q - (b' - e'*x) * y_mul
  refine ⟨⟨hv, hw, rfl, (eq_quad hv hw rfl).mpr hvq.2⟩, ?_⟩
  intro x y hx hy ey ex
  have ev := positiveQuadraticRoot_unique hH hC hx hv ((eq_quad hx hy ey).mp ex) hvq.2
  change x = v at ev
  change (x,y) = (v,w)
  exact Prod.ext ev (by rw [ey, ev])

/-- Li–Wang (1996), *The BKK root count in Cⁿ*, Theorem 1.1, specialized to
the common seven-monomial support in §3 of the manuscript. The convex hull is
the subset of the unit cube where the coordinate sum is at most two, of volume
5/6. Monotonicity gives mixed volume at most 3! · 5/6 for contained supports.
A regular real torus zero lifts to a simple, isolated complex torus zero. -/
def SevenMonomialBound : Prop :=
  ∀ (a : Species → Reactant → ℝ) (F : Vec → Vec),
    (∀ u i, F u i = ∑ r, a i r * monomial r (fromCoords u)) →
    {u | F u = 0 ∧ Torus u ∧ detAt F u ≠ 0}.encard ≤ 5

private theorem field_supported (c : Coeff) :
    ∃ a : Species → Reactant → ℝ,
      ∀ u i, field c u i = ∑ r, a i r * monomial r (fromCoords u) := by
  refine ⟨![![c.A 0, -c.D 0, c.P 0 1, c.P 0 2, -c.K 0 1, -c.K 0 2, 0],
            ![c.A 1, c.P 1 0, -c.D 1, c.P 1 2, -c.K 1 0, 0, -c.K 1 2],
            ![c.A 2, c.P 2 0, c.P 2 1, -c.D 2, c.μ, -c.K 2 0, -c.K 2 1]], ?_⟩
  intro u i
  have e0 : Finset.univ.erase (0 : Species) = {1, 2} := by decide
  have e1 : Finset.univ.erase (1 : Species) = {0, 2} := by decide
  have e2 : Finset.univ.erase (2 : Species) = {0, 1} := by decide
  fin_cases i <;>
    simp [field, cross, monomial, fromCoords, e0, e1, e2, Fin.sum_univ_succ] <;> ring

/-- The regular-data conclusion of §6. Adding one exterior zero restricts
the interior count to four, and degree minus one then gives three and two. -/
theorem count_regular_with_exterior (D : DegreeFacts) (bkk : SevenMonomialBound)
    (c : Coeff) (hc : Strict c) (hreg : RegularData c)
    (hex : ∃ v, field c v = 0 ∧ ¬ Positive v) :
    {u | Positive u ∧ field c u = 0}.encard ≤ 3 ∧
    {u | Positive u ∧ field c u = 0 ∧ detAt (field c) u < 0}.encard ≤ 2 := by
  classical
  let T := {u | field c u = 0 ∧ Torus u ∧ detAt (field c) u ≠ 0}
  let Z := {u | Positive u ∧ field c u = 0}
  obtain ⟨a, ha⟩ := field_supported c
  have hT : T.encard ≤ 5 := bkk a (field c) ha
  obtain ⟨v, hv, hvp⟩ := hex
  have hsub : insert v Z ⊆ T := by
    intro u hu
    rcases Set.mem_insert_iff.mp hu with e | hz
    · subst u
      exact ⟨hv, hreg v hv⟩
    · exact ⟨hz.2, hreg u hz.2⟩
  have hZ : (insert v Z).encard ≤ 5 := (Set.encard_le_encard hsub).trans hT
  have h4 : Z.encard ≤ 4 := by
    rw [Set.encard_insert_of_notMem (show v ∉ Z from fun h => hvp h.1)] at hZ
    rw [show (5 : ℕ∞) = 4 + 1 by decide] at hZ
    exact (ENat.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).mp hZ
  have hfin : Z.Finite := Set.finite_of_encard_le_coe h4
  let roots := hfin.toFinset
  have hcard : roots.card ≤ 4 := by
    simpa [roots, Set.Finite.encard_eq_coe_toFinset_card hfin] using h4
  obtain ⟨R, hR, hin, hall⟩ := positive_box c hc
  have hsmooth : ContDiff ℝ 1 (field c) := (field_smooth c).of_le le_top
  have hroots (u : Vec) : u ∈ roots ↔ u ∈ OpenBox R ∧ field c u = 0 := by
    rw [Set.Finite.mem_toFinset]
    exact ⟨fun h => ⟨hall u h.1 h.2, h.2⟩, fun h => ⟨fun i => (h.1 i).1, h.2⟩⟩
  have hd := D.regular_sum (OpenBox R) (field c) roots (openBox_open R)
    (openBox_closure_compact R) hsmooth (boundary_nonzero hin) hroots
    (fun u hu => (hreg u ((hroots u).mp hu).2).2)
  have hsum := (degree_inward D hR hsmooth.continuous hin).symm.trans hd
  obtain ⟨hodd, hn⟩ := card_signs hsum.symm
  have h3 : roots.card ≤ 3 := by omega
  have h2 : (roots.filter fun u => detAt (field c) u < 0).card ≤ 2 := by omega
  constructor
  · simpa [Z, roots, Set.Finite.encard_eq_coe_toFinset_card hfin] using h3
  · have eqset : {u | Positive u ∧ field c u = 0 ∧ detAt (field c) u < 0} =
        ↑(roots.filter fun u => detAt (field c) u < 0) := by
      ext u
      simp [roots, Z, and_assoc]
    rw [eqset, Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast h2

def nonnegativeRay : Set ℝ := Set.Ici 0

private theorem continuousOn_pairValues {a b d e a' b' d' e' : ℝ → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hd : Continuous d) (he : Continuous e)
    (ha' : Continuous a') (hb' : Continuous b') (hd' : Continuous d') (he' : Continuous e')
    (pos : ∀ t ∈ nonnegativeRay, 0 < a t ∧ 0 < b t ∧ 0 < d t ∧ 0 < e t ∧
      0 < a' t ∧ 0 < b' t ∧ 0 < d' t ∧ 0 < e' t) :
    ContinuousOn (fun t => pairValues (a t) (b t) (d t) (e t) (a' t) (b' t) (d' t) (e' t))
      nonnegativeRay := by
  let C t := a' t * d t + b' t * a t
  let E t := a' t * e t + b' t * b t
  let F t := d' t * d t + e' t * a t
  let H t := d' t * e t + e' t * b t
  let B t := F t - E t
  let v t := positiveQuadraticRoot (H t) (B t) (C t)
  have HC : Continuous H := (hd'.mul he).add (he'.mul hb)
  have CC : Continuous C := (ha'.mul hd).add (hb'.mul ha)
  have BC : Continuous B := ((hd'.mul hd).add (he'.mul ha)).sub ((ha'.mul he).add (hb'.mul hb))
  have Hpos (t : ℝ) (ht : t ∈ nonnegativeRay) : 0 < H t := by
    obtain ⟨_, hb, _, he, _, _, hd', he'⟩ := pos t ht
    dsimp [H]
    positivity
  have vpos (t : ℝ) (ht : t ∈ nonnegativeRay) : 0 < v t := by
    obtain ⟨ha, _, hd, _, ha', hb', _, _⟩ := pos t ht
    exact (positiveQuadraticRoot_spec (B := B t) (Hpos t ht)
      (show 0 < C t by dsimp [C]; positivity)).1
  have hv : ContinuousOn v nonnegativeRay := by
    refine ((Real.continuous_sqrt.comp ?_).sub BC).continuousOn.div
      (continuous_const.mul HC).continuousOn ?_
    · exact (BC.pow 2).add ((continuous_const.mul HC).mul CC)
    · intro t ht
      exact (mul_pos (by norm_num) (Hpos t ht)).ne'
  refine hv.prodMk ?_
  refine (ha.continuousOn.add (hb.continuousOn.mul hv)).div
    (hd.continuousOn.add (he.continuousOn.mul hv)) ?_
  intro t ht
  obtain ⟨_, _, hd, he, _, _, _, _⟩ := pos t ht
  exact (add_pos hd (mul_pos he (vpos t ht))).ne'

private def mixedPoint (i j : Species) (t v w : ℝ) : Vec :=
  fun l => if l = i then t else if l = j then -v else -w

private def mixedLoss (c : Coeff) (k : Species) : ℝ := if k = 2 then c.μ else 0

private theorem mixedPoint_eq (c : Coeff) (i j k : Species)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hj : j ≠ 2) (t v w : ℝ) :
    field c (mixedPoint i j t v w) j =
      c.A j + c.P j i * t + (c.D j + c.K j i * t) * v - (c.P j k + c.K j k * v) * w ∧
    field c (mixedPoint i j t v w) k =
      c.A k + c.P k i * t + (c.D k + c.K k i * t) * w -
        (c.P k j + mixedLoss c k * t + c.K k j * w) * v ∧
    field c (mixedPoint i j t v w) i =
      c.A i - c.D i * t + (c.K i j * t - c.P i j) * v + (c.K i k * t - c.P i k) * w +
        mixedLoss c i * v * w := by
  have e0 : Finset.univ.erase (0 : Species) = {1, 2} := by decide
  have e1 : Finset.univ.erase (1 : Species) = {0, 2} := by decide
  have e2 : Finset.univ.erase (2 : Species) = {0, 1} := by decide
  refine ⟨?_, ?_, ?_⟩ <;>
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp_all [mixedPoint, field, cross, mixedLoss] <;> ring

private theorem ratio_lower {A D P K p k v t : ℝ}
    (hA : 0 < A) (hD : 0 < D) (hp : 0 < p) (hk : 0 < k) (hv : 0 < v) (ht : 0 ≤ t) :
    min (P / p) (K / k) * t ≤ mobius (A + P*t) (D + K*t) p k v := by
  let l := min (P / p) (K / k)
  have h1 := (le_div_iff₀ hp).mp (min_le_left (P / p) (K / k))
  have h2 := (le_div_iff₀ hk).mp (min_le_right (P / p) (K / k))
  have hlt1 := mul_le_mul_of_nonneg_right h1 ht
  have hlt2 := mul_le_mul_of_nonneg_right h2 (mul_nonneg ht hv.le)
  unfold mobius
  apply (le_div_iff₀ (show 0 < p + k*v by positivity)).mpr
  change l * t * (p + k*v) ≤ _
  change l*p*t ≤ P*t at hlt1
  change l*k*(t*v) ≤ K*(t*v) at hlt2
  linarith [mul_pos hD hv]

/-- The negative-pair branch in the manuscript lemma `lem:neg-pair`, with the fixed coordinate `i`.
The two remaining indices are ordered so that the first equation is unmixed. -/
theorem negative_pair_branch (c : Coeff) (hc : Strict c) (i : Species) :
    ∃ b : ℝ → Vec, ContinuousOn b nonnegativeRay ∧
      (∀ t ∈ nonnegativeRay, b t i = t ∧
        (∀ j, j ≠ i → b t j < 0 ∧ field c (b t) j = 0) ∧
        (∀ u : Vec, u i = t → (∀ j, j ≠ i → u j < 0 ∧ field c u j = 0) → u = b t)) ∧
      (∃ T > 0, 0 < field c (b T) i) := by
  have others : ∃ j k : Species, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ j ≠ 2 := by
    fin_cases i
    · exact ⟨1, 2, by decide, by decide, by decide, by decide⟩
    · exact ⟨0, 2, by decide, by decide, by decide, by decide⟩
    · exact ⟨0, 1, by decide, by decide, by decide, by decide⟩
  obtain ⟨j, k, hij, hik, hjk, hj⟩ := others
  have cover (n : Species) : n = i ∨ n = j ∨ n = k := by
    fin_cases n <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
  let a t := c.A j + c.P j i * t
  let b t := c.D j + c.K j i * t
  let a' t := c.A k + c.P k i * t
  let b' t := c.D k + c.K k i * t
  let d' t := c.P k j + mixedLoss c k * t
  let q t := pairValues (a t) (b t) (c.P j k) (c.K j k) (a' t) (b' t) (d' t) (c.K k j)
  let u t := mixedPoint i j t (q t).1 (q t).2
  have hm (n : Species) : 0 ≤ mixedLoss c n := by
    unfold mixedLoss
    split <;> first | exact hc.1 | exact le_rfl
  have pos (t : ℝ) (ht : t ∈ nonnegativeRay) :
      0 < a t ∧ 0 < b t ∧ 0 < c.P j k ∧ 0 < c.K j k ∧
      0 < a' t ∧ 0 < b' t ∧ 0 < d' t ∧ 0 < c.K k j := by
    have ht' : 0 ≤ t := ht
    exact ⟨add_pos_of_pos_of_nonneg (hc.2.1 j) (mul_nonneg (hc.2.2.2.1 j i hij.symm).le ht'),
      add_pos_of_pos_of_nonneg (hc.2.2.1 j) (mul_nonneg (hc.2.2.2.2 j i hij.symm).le ht'),
      hc.2.2.2.1 j k hjk, hc.2.2.2.2 j k hjk,
      add_pos_of_pos_of_nonneg (hc.2.1 k) (mul_nonneg (hc.2.2.2.1 k i hik.symm).le ht'),
      add_pos_of_pos_of_nonneg (hc.2.2.1 k) (mul_nonneg (hc.2.2.2.2 k i hik.symm).le ht'),
      add_pos_of_pos_of_nonneg (hc.2.2.2.1 k j hjk.symm) (mul_nonneg (hm k) ht'),
      hc.2.2.2.2 k j hjk.symm⟩
  have hpair (t : ℝ) (ht : t ∈ nonnegativeRay) := by
    obtain ⟨a0,b0,d0,e0,a1,b1,d1,e1⟩ := pos t ht
    exact positive_pair a0 b0 d0 e0 a1 b1 d1 e1
  have uj (t : ℝ) : u t j = -(q t).1 := by simp [u, mixedPoint, hij.symm]
  have uk (t : ℝ) : u t k = -(q t).2 := by simp [u, mixedPoint, hik.symm, hjk.symm]
  have ui (t : ℝ) : u t i = t := by simp [u, mixedPoint]
  refine ⟨u, ?_, ?_, ?_⟩
  · have qc : ContinuousOn q nonnegativeRay :=
      continuousOn_pairValues (by fun_prop) (by fun_prop) continuous_const continuous_const
        (by fun_prop) (by fun_prop) (by fun_prop) continuous_const pos
    refine continuousOn_pi.mpr fun n => ?_
    unfold u mixedPoint
    by_cases e : n = i
    · simp only [e, ite_true]
      exact continuousOn_id
    · simp only [e, ite_false]
      by_cases f : n = j
      · simp only [f, ite_true]
        exact qc.fst.neg
      · simp only [f, ite_false]
        exact qc.snd.neg
  · intro t ht
    have ⟨hq, huniq⟩ := hpair t ht
    change (0 < (q t).1 ∧ 0 < (q t).2 ∧
      (q t).2 = mobius (a t) (b t) (c.P j k) (c.K j k) (q t).1 ∧
      (q t).1 = mobius (a' t) (b' t) (d' t) (c.K k j) (q t).2) at hq
    obtain ⟨hv, hw, ew, ev⟩ := hq
    have eqs := mixedPoint_eq c i j k hij hik hjk hj t (q t).1 (q t).2
    have j_rhs (v : ℝ) (hv : 0 < v) : 0 < c.P j k + c.K j k * v :=
      add_pos (hc.2.2.2.1 j k hjk) (mul_pos (hc.2.2.2.2 j k hjk) hv)
    have k_rhs (w : ℝ) (hw : 0 < w) : 0 < d' t + c.K k j * w :=
      add_pos (pos t ht).2.2.2.2.2.2.1 (mul_pos (hc.2.2.2.2 k j hjk.symm) hw)
    refine ⟨ui t, ?_, ?_⟩
    · intro n hn
      rcases cover n with e | e | e
      · exact (hn e).elim
      · subst n
        refine ⟨by rw [uj]; exact neg_lt_zero.mpr hv, ?_⟩
        change field c (mixedPoint i j t (q t).1 (q t).2) j = 0
        rw [eqs.1]
        have f := (eq_div_iff (j_rhs _ hv).ne').mp ew
        dsimp [a, b] at f
        linarith
      · subst n
        refine ⟨by rw [uk]; exact neg_lt_zero.mpr hw, ?_⟩
        change field c (mixedPoint i j t (q t).1 (q t).2) k = 0
        rw [eqs.2.1]
        have f := (eq_div_iff (k_rhs _ hw).ne').mp ev
        dsimp [a', b', d'] at f
        linarith
    · intro w hwi hother
      let v₁ := -w j
      let v₂ := -w k
      have hv₁ : 0 < v₁ := neg_pos.mpr (hother j hij.symm).1
      have hv₂ : 0 < v₂ := neg_pos.mpr (hother k hik.symm).1
      have he : mixedPoint i j t v₁ v₂ = w := by
        funext n
        rcases cover n with e | e | e
        · subst n; simp [mixedPoint,hwi]
        · subst n; simp [mixedPoint,hij.symm,v₁]
        · subst n; simp [mixedPoint,hik.symm,hjk.symm,v₂]
      have ef := mixedPoint_eq c i j k hij hik hjk hj t v₁ v₂
      rw [he, (hother j hij.symm).2, (hother k hik.symm).2] at ef
      have e₂ : v₂ = mobius (a t) (b t) (c.P j k) (c.K j k) v₁ := by
        apply (eq_div_iff (j_rhs _ hv₁).ne').mpr
        dsimp [a,b]
        linarith [ef.1]
      have e₁ : v₁ = mobius (a' t) (b' t) (d' t) (c.K k j) v₂ := by
        apply (eq_div_iff (k_rhs _ hv₂).ne').mpr
        dsimp [a', b', d']
        linarith [ef.2.1]
      have evw : (v₁,v₂) = q t := huniq _ _ hv₁ hv₂ e₂ e₁
      rw [← he, show v₁ = (q t).1 from congrArg Prod.fst evw,
        show v₂ = (q t).2 from congrArg Prod.snd evw]
  · let l := min (c.P j i / c.P j k) (c.K j i / c.K j k)
    have hl : 0 < l := lt_min
      (div_pos (hc.2.2.2.1 j i hij.symm) (hc.2.2.2.1 j k hjk))
      (div_pos (hc.2.2.2.2 j i hij.symm) (hc.2.2.2.2 j k hjk))
    let T := 1 + c.P i j / c.K i j + (2 * c.P i k) / c.K i k +
      (2 * c.D i) / (c.K i k * l)
    have pij := hc.2.2.2.1 i j hij
    have pik := hc.2.2.2.1 i k hik
    have kij := hc.2.2.2.2 i j hij
    have kik := hc.2.2.2.2 i k hik
    have hD := hc.2.2.1 i
    have hT : 0 < T := by dsimp [T]; positivity
    have hT' : T ∈ nonnegativeRay := hT.le
    have ⟨hq, _⟩ := hpair T hT'
    change (0 < (q T).1 ∧ 0 < (q T).2 ∧
      (q T).2 = mobius (a T) (b T) (c.P j k) (c.K j k) (q T).1 ∧ _) at hq
    obtain ⟨hv, hw, ew, _⟩ := hq
    have hlow : l*T ≤ (q T).2 := by
      rw [ew]
      exact ratio_lower (hc.2.1 j) (hc.2.2.1 j) (hc.2.2.2.1 j k hjk) (hc.2.2.2.2 j k hjk) hv hT.le
    have d₁ : c.P i j / c.K i j < T := by
      dsimp [T]
      linarith [div_pos (mul_pos (by norm_num : 0 < (2:ℝ)) pik) kik,
        div_pos (mul_pos (by norm_num : 0 < (2:ℝ)) (hc.2.2.1 i)) (mul_pos kik hl)]
    have d₂ : (2 * c.P i k) / c.K i k < T := by
      dsimp [T]
      linarith [div_pos pij kij,
        div_pos (mul_pos (by norm_num : 0 < (2:ℝ)) (hc.2.2.1 i)) (mul_pos kik hl)]
    have d₃ : (2 * c.D i) / (c.K i k * l) < T := by
      dsimp [T]
      linarith [div_pos pij kij, div_pos (mul_pos (by norm_num : 0 < (2:ℝ)) pik) kik]
    have dj := (div_lt_iff₀ kij).mp d₁
    have dk := (div_lt_iff₀ kik).mp d₂
    have dD := (div_lt_iff₀ (mul_pos kik hl)).mp d₃
    have hmulj : 0 ≤ (c.K i j * T - c.P i j) * (q T).1 :=
      mul_nonneg (sub_nonneg.mpr (by linarith)) hv.le
    have hmix : 0 ≤ mixedLoss c i * (q T).1 * (q T).2 :=
      mul_nonneg (mul_nonneg (hm i) hv.le) hw.le
    have hdom : c.D i * T < (c.K i k * T - c.P i k) * (q T).2 := by
      have hfac : c.K i k * T / 2 < c.K i k * T - c.P i k := by linarith
      have e := mul_lt_mul_of_pos_right hfac hw
      have f := mul_le_mul_of_nonneg_left hlow
        (show 0 ≤ c.K i k * T / 2 by positivity)
      have g := mul_lt_mul_of_pos_right dD hT
      linarith
    refine ⟨T, hT, ?_⟩
    change 0 < field c (mixedPoint i j T (q T).1 (q T).2) i
    rw [(mixedPoint_eq c i j k hij hik hjk hj T (q T).1 (q T).2).2.2]
    linarith [hc.2.1 i]

/-- A point on the coordinate face with the other coordinates and equations
matching the negative-pair branch. -/
def MissingPoint (c : Coeff) (i : Species) (u : Vec) : Prop :=
  u i = 0 ∧ ∀ j, j ≠ i → u j < 0 ∧ field c u j = 0

theorem mixed_sign_zero (c : Coeff) (hc : Strict c) {i : Species} {u : Vec}
    (hu : MissingPoint c i u) (hneg : field c u i < 0) :
    ∃ v, 0 < v i ∧ (∀ j, j ≠ i → v j < 0) ∧ field c v = 0 := by
  obtain ⟨b, hb, hbranch, T, hT, hpos⟩ := negative_pair_branch c hc i
  have zu : u = b 0 := (hbranch 0 le_rfl).2.2 u hu.1 hu.2
  let f : ℝ → ℝ := fun t => field c (b t) i
  have hf : ContinuousOn f (Set.Icc 0 T) := by
    apply (((continuous_apply i).comp (field_smooth c).continuous).comp_continuousOn hb).mono
    exact fun _ h => h.1
  have hfneg : f 0 < 0 := by simpa only [zu] using hneg
  obtain ⟨t, ht, eq⟩ := intermediate_value_Icc hT.le hf
    (show 0 ∈ Set.Icc (f 0) (f T) from ⟨hfneg.le, hpos.le⟩)
  have htpos : 0 < t := lt_of_le_of_ne ht.1 fun e => hfneg.ne (by simpa only [← e] using eq)
  have h := hbranch t ht.1
  refine ⟨b t, h.1.symm ▸ htpos, fun j hj => (h.2.1 j hj).1, ?_⟩
  ext j
  by_cases e : j = i
  · subst j; exact eq
  · exact (h.2.1 j e).2

noncomputable def reflected (c : Coeff) (ε : ℝ) (u : Vec) : Vec :=
  fun i => field c (-u) i - ε * (u i)^2

theorem reflected_smooth (c : Coeff) :
    ContDiff ℝ ⊤ (fun p : ℝ × Vec => reflected c p.1 p.2) := by
  refine contDiff_pi.mpr fun i => ?_
  have pr : ContDiff ℝ ⊤ (fun p : ℝ × Vec => p.2 i) :=
    (contDiff_apply ℝ (fun _ : Species => ℝ) i).comp contDiff_snd
  exact (((contDiff_apply ℝ (fun _ : Species => ℝ) i).comp
    ((field_smooth c).comp contDiff_snd.neg))).sub (contDiff_fst.mul (pr.pow 2))

theorem reflected_eq (c : Coeff) (ε : ℝ) (u : Vec) (i : Species) :
    reflected c ε u i =
      c.A i + c.D i * u i - ε * (u i)^2 -
        ∑ j ∈ Finset.univ.erase i, (c.P i j + c.K i j * u i) * u j
      + cross c u i := by
  have hm : cross c (-u) i = cross c u i := by
    unfold cross
    split <;> simp [Pi.neg_apply]
  unfold reflected field
  rw [hm]
  simp only [Pi.neg_apply, mul_neg, sub_neg_eq_add, Finset.sum_neg_distrib]
  ring

private theorem cross_face (c : Coeff) {u : Vec} {i k : Species}
    (hik : i ≠ k) (hk : u k = 0) : cross c u i = 0 := by
  by_cases hi : i = 2
  · subst i
    fin_cases k <;> simp_all [cross]
  · exact ite_eq_right hi

private theorem loss_sum_nonneg (c : Coeff) (hc : Strict c) {u : Vec} (hu : ∀ i, 0 ≤ u i)
    (i : Species) :
    0 ≤ ∑ j ∈ Finset.univ.erase i, (c.P i j + c.K i j * u i) * u j := by
  apply Finset.sum_nonneg
  intro j hj
  have h := (Finset.mem_erase.mp hj).1.symm
  exact mul_nonneg (add_nonneg (hc.2.2.2.1 i j h).le
    (mul_nonneg (hc.2.2.2.2 i j h).le (hu i))) (hu j)

private theorem reflected_pair_bound (c : Coeff) (hc : Strict c) {ε : ℝ} (he : 0 ≤ ε)
    {u : Vec} (hu : ∀ i, 0 ≤ u i) {i j : Species} (hij : i ≠ j)
    (hcross : cross c u i = 0) (heq : reflected c ε u i = 0) :
    u j ≤ max (c.A i / c.P i j) (c.D i / c.K i j) := by
  let M := max (c.A i / c.P i j) (c.D i / c.K i j)
  have hp := hc.2.2.2.1 i j hij
  have hk := hc.2.2.2.2 i j hij
  have hA := (div_le_iff₀ hp).mp (le_max_left (c.A i / c.P i j) (c.D i / c.K i j))
  have hD := (div_le_iff₀ hk).mp (le_max_right (c.A i / c.P i j) (c.D i / c.K i j))
  have hD' := mul_le_mul_of_nonneg_right hD (hu i)
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have hsum := Finset.single_le_sum (f := fun k => (c.P i k + c.K i k * u i) * u k)
    (fun k hk' => by
      have hik := (Finset.mem_erase.mp hk').1.symm
      exact mul_nonneg (add_nonneg (hc.2.2.2.1 i k hik).le
        (mul_nonneg (hc.2.2.2.2 i k hik).le (hu i))) (hu k)) hj
  rw [reflected_eq, hcross, add_zero] at heq
  have hs : (c.P i j + c.K i j * u i) * u j ≤ (c.P i j + c.K i j * u i) * M := by
    have hh := mul_nonneg he (sq_nonneg (u i))
    linarith
  exact le_of_mul_le_mul_left hs (add_pos_of_pos_of_nonneg hp (mul_nonneg hk.le (hu i)))

noncomputable def reflectedBound (c : Coeff) : ℝ :=
  1 + ∑ i : Species, ∑ j : Species, max |c.A i / c.P i j| |c.D i / c.K i j|

private theorem pair_le_reflectedBound (c : Coeff) (i j : Species) :
    max (c.A i / c.P i j) (c.D i / c.K i j) ≤ reflectedBound c := by
  have h₁ := Finset.single_le_sum
    (f := fun l : Species => max |c.A i / c.P i l| |c.D i / c.K i l|)
    (fun l _ => (abs_nonneg _).trans (le_max_left _ _)) (Finset.mem_univ j)
  have h₂ := Finset.single_le_sum
    (f := fun k : Species => ∑ l : Species, max |c.A k / c.P k l| |c.D k / c.K k l|)
    (fun k _ => Finset.sum_nonneg fun l _ => (abs_nonneg _).trans (le_max_left _ _))
    (Finset.mem_univ i)
  have h₀ := max_le_max (le_abs_self (c.A i / c.P i j)) (le_abs_self (c.D i / c.K i j))
  unfold reflectedBound
  linarith

theorem reflected_zero_bound (c : Coeff) (hc : Strict c) {ε : ℝ} (he : 0 ≤ ε)
    {u : Vec} (hu : ∀ i, 0 ≤ u i) (hz : reflected c ε u = 0) :
    u ∈ ClosedBox (fun _ => reflectedBound c) := by
  have h (i j : Species) (hij : i ≠ j) (hi : i ≠ 2) : u j ≤ reflectedBound c :=
    (reflected_pair_bound c hc he hu hij (ite_eq_right hi) (congrFun hz i)).trans
      (pair_le_reflectedBound c i j)
  intro j
  refine ⟨hu j, ?_⟩
  fin_cases j
  · exact h 1 0 (by decide) (by decide)
  · exact h 0 1 (by decide) (by decide)
  · exact h 0 2 (by decide) (by decide)

open Filter Topology

private theorem closed_parameter_image {K : Set Vec} (hK : IsCompact K)
    {S : Set (ℝ × Vec)} (hS : IsClosed S) :
    IsClosed {ε | ∃ u ∈ K, (ε,u) ∈ S} := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let T : (ℝ × K) → (ℝ × Vec) := fun p => (p.1, p.2)
  have Tcont : Continuous T := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  convert isClosedMap_fst_of_compactSpace (T ⁻¹' S) (hS.preimage Tcont) using 1
  ext ε
  constructor
  · rintro ⟨u, hu, hs⟩
    exact ⟨(ε, ⟨u,hu⟩), hs, rfl⟩
  · rintro ⟨⟨e, u⟩, hu, rfl⟩
    exact ⟨u, u.property, hu⟩

private theorem closed_constraints (c : Coeff) (i j k : Species) :
    IsClosed {p : ℝ × Vec | p.2 k = 0 ∧ reflected c p.1 p.2 i = 0 ∧
      reflected c p.1 p.2 j = 0 ∧ reflected c p.1 p.2 k ≤ 0} :=
  let hc := (reflected_smooth c).continuous
  (isClosed_eq ((continuous_apply k).comp continuous_snd) continuous_const).inter
    ((isClosed_eq ((continuous_apply i).comp hc) continuous_const).inter
    ((isClosed_eq ((continuous_apply j).comp hc) continuous_const).inter
     (isClosed_le ((continuous_apply k).comp hc) continuous_const)))

private theorem nonzero_present_pair (c : Coeff) (hc : Strict c)
    {u : Vec} {i j k : Species} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hu : ∀ l, 0 ≤ u l) (hk : u k = 0)
    (ei : reflected c 0 u i = 0) (ej : reflected c 0 u j = 0) :
    0 < u i ∧ 0 < u j := by
  have cover (l : Species) : l = i ∨ l = j ∨ l = k := by
    fin_cases l <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
  have loss_zero (a : Species) (h : ∀ l, l ≠ a → u l = 0) :
      ∑ l ∈ Finset.univ.erase a, (c.P a l + c.K a l * u a) * u l = 0 := by
    apply Finset.sum_eq_zero
    intro l hl
    rw [h l (Finset.mem_erase.mp hl).1, mul_zero]
  constructor
  · by_contra! hi
    have hi' := le_antisymm hi (hu i)
    have e := loss_zero j (fun l hn => by
      rcases cover l with f | f | f
      · rw [f, hi']
      · exact (hn f).elim
      · rw [f, hk])
    rw [reflected_eq, cross_face c hjk hk, e] at ej
    linarith [hc.2.1 j, mul_nonneg (hc.2.2.1 j).le (hu j)]
  · by_contra! hj
    have hj' := le_antisymm hj (hu j)
    have e := loss_zero i (fun l hn => by
      rcases cover l with f | f | f
      · exact (hn f).elim
      · rw [f, hj']
      · rw [f, hk])
    rw [reflected_eq, cross_face c hik hk, e] at ei
    linarith [hc.2.1 i, mul_nonneg (hc.2.2.1 i).le (hu i)]

theorem no_saturated_two_face (c : Coeff) (hc : Strict c)
    (hm : ∀ i u, MissingPoint c i u → 0 < field c u i) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ u : Vec, (∀ l, 0 ≤ u l) →
      ∀ i j k : Species, i ≠ j → i ≠ k → j ≠ k → u k = 0 →
        reflected c ε u i = 0 → reflected c ε u j = 0 → 0 < reflected c ε u k := by
  have run (i j k : Species) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ u : Vec, (∀ l, 0 ≤ u l) → u k = 0 →
        reflected c ε u i = 0 → reflected c ε u j = 0 → 0 < reflected c ε u k := by
    let K := ClosedBox (fun _ => reflectedBound c)
    let S : Set (ℝ × Vec) := {p | p.2 k = 0 ∧ reflected c p.1 p.2 i = 0 ∧
      reflected c p.1 p.2 j = 0 ∧ reflected c p.1 p.2 k ≤ 0}
    let Bad : Set ℝ := {ε | ∃ u ∈ K, (ε, u) ∈ S}
    have hclosed : IsClosed Bad :=
      closed_parameter_image (closedBox_compact _) (closed_constraints c i j k)
    have cover (l : Species) : l = i ∨ l = j ∨ l = k := by
      fin_cases l <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
    have h₀ : (0 : ℝ) ∉ Bad := by
      rintro ⟨u, hu, hk, ei, ej, ek⟩
      have ⟨hi, hj⟩ := nonzero_present_pair c hc hij hik hjk (fun l => (hu l).1) hk ei ej
      change u k = 0 at hk
      have eq (l : Species) : reflected c 0 u l = field c (-u) l := by simp [reflected]
      have hmp : MissingPoint c k (-u) := by
        refine ⟨by simp [hk], ?_⟩
        intro l hl
        rcases cover l with f | f | f
        · subst l; exact ⟨neg_lt_zero.mpr hi, (eq i).symm.trans ei⟩
        · subst l; exact ⟨neg_lt_zero.mpr hj, (eq j).symm.trans ej⟩
        · exact (hl f).elim
      exact (not_lt_of_ge ek) (by rw [eq]; exact hm k (-u) hmp)
    have hev₀ : ∀ᶠ ε in 𝓝 (0 : ℝ), ε ∉ Bad := hclosed.isOpen_compl.mem_nhds h₀
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∉ Bad :=
      hev₀.filter_mono nhdsWithin_le_nhds
    filter_upwards [hev, self_mem_nhdsWithin] with ε he hε
    intro u hu hk ei ej
    by_contra! ek
    have he0 : 0 ≤ ε := le_of_lt hε
    have bi := (reflected_pair_bound c hc he0 hu hij.symm (cross_face c hjk hk) ej).trans
      (pair_le_reflectedBound c j i)
    have bj := (reflected_pair_bound c hc he0 hu hij (cross_face c hik hk) ei).trans
      (pair_le_reflectedBound c i j)
    apply he
    refine ⟨u, fun l => ⟨hu l, ?_⟩, hk, ei, ej, ek⟩
    rcases cover l with f | f | f
    · simpa [f] using bi
    · simpa [f] using bj
    · simpa only [f, hk] using (hu i).trans bi
  have all : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ i j k : Species, i ≠ j → i ≠ k → j ≠ k →
        ∀ u : Vec, (∀ l, 0 ≤ u l) → u k = 0 → reflected c ε u i = 0 →
          reflected c ε u j = 0 → 0 < reflected c ε u k := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun k => ?_
    by_cases h : i ≠ j ∧ i ≠ k ∧ j ≠ k
    · filter_upwards [run i j k h.1 h.2.1 h.2.2] with ε he
      exact fun _ _ _ => he
    · exact Eventually.of_forall fun ε hij hik hjk => (h ⟨hij,hik,hjk⟩).elim
  filter_upwards [all] with ε h
  intro u hu i j k hij hik hjk hk hi hj
  exact h i j k hij hik hjk u hu hk hi hj

noncomputable def axisRoot (c : Coeff) (ε : ℝ) (i : Species) : ℝ :=
  positiveQuadraticRoot ε (-c.D i) (c.A i)

noncomputable def axisPoint (c : Coeff) (ε : ℝ) (i : Species) : Vec :=
  Pi.single i (axisRoot c ε i)

private theorem reflected_axis_self (c : Coeff) (ε r : ℝ) (i : Species) :
    reflected c ε (Pi.single i r) i = c.A i + c.D i * r - ε*r^2 := by
  rw [reflected_eq]
  have hs : ∑ j ∈ Finset.univ.erase i,
      (c.P i j + c.K i j * (Pi.single i r : Vec) i) * (Pi.single i r : Vec) j = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    simp [Pi.single_eq_of_ne (Finset.mem_erase.mp hj).1]
  have hc : cross c (Pi.single i r) i = 0 := by
    fin_cases i <;> simp [cross]
  rw [hs, hc, sub_zero, add_zero, Pi.single_eq_same]

private theorem reflected_axis_absent (c : Coeff) (ε r : ℝ) {i j : Species} (hij : i ≠ j) :
    reflected c ε (Pi.single i r) j = c.A j - c.P j i * r := by
  rw [reflected_eq]
  have hc : cross c (Pi.single i r) j = 0 := by
    fin_cases i <;> fin_cases j <;> simp_all [cross]
  rw [hc, add_zero, Pi.single_eq_of_ne hij.symm]
  simp only [mul_zero, zero_pow (by decide : (2:ℕ) ≠ 0), add_zero, sub_zero]
  rw [Finset.sum_eq_single i]
  · simp
  · intro l _ hl
    simp [Pi.single_eq_of_ne hl]
  · simp [hij]

private theorem axisRoot_spec (c : Coeff) (hc : Strict c) {ε : ℝ} (hε : 0 < ε) (i : Species) :
    0 < axisRoot c ε i ∧ c.D i < ε * axisRoot c ε i ∧
    reflected c ε (axisPoint c ε i) i = 0 := by
  have ⟨hp, he⟩ := positiveQuadraticRoot_spec (B := -c.D i) hε (hc.2.1 i)
  change 0 < axisRoot c ε i at hp
  change ε * (axisRoot c ε i)^2 + (-c.D i) * axisRoot c ε i - c.A i = 0 at he
  refine ⟨hp, ?_, ?_⟩
  · by_contra! hn
    have hn' := mul_le_mul_of_nonneg_right hn hp.le
    linarith [hc.2.1 i]
  · rw [axisPoint, reflected_axis_self]
    linarith

theorem axis_absent_negative (c : Coeff) (hc : Strict c) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i j, i ≠ j → reflected c ε (axisPoint c ε i) j < 0 := by
  refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
  by_cases hij : i ≠ j
  · have h₁ := hc.2.2.2.1 j i hij.symm
    have d := div_pos (mul_pos h₁ (hc.2.2.1 i)) (hc.2.1 j)
    have ef : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < c.P j i * c.D i / c.A j :=
      (eventually_lt_nhds d).filter_mono nhdsWithin_le_nhds
    filter_upwards [ef, self_mem_nhdsWithin] with ε he hε
    intro _
    have hp : 0 < ε := hε
    have hh := (lt_div_iff₀ (hc.2.1 j)).mp he
    have hg := mul_lt_mul_of_pos_left (axisRoot_spec c hc hp i).2.1 h₁
    have hm : ε * c.A j < ε * (c.P j i * axisRoot c ε i) := by linarith
    rw [axisPoint, reflected_axis_absent c ε _ hij]
    exact sub_neg.mpr (lt_of_mul_lt_mul_left hm hp.le)
  · exact Eventually.of_forall fun _ h => (hij h).elim

private theorem axis_root_unique (c : Coeff) (hc : Strict c) {ε r : ℝ}
    (hε : 0 < ε) (hr : 0 < r) (i : Species)
    (hz : reflected c ε (Pi.single i r) i = 0) : r = axisRoot c ε i := by
  have h := positiveQuadraticRoot_spec (B := -c.D i) hε (hc.2.1 i)
  rw [reflected_axis_self] at hz
  exact positiveQuadraticRoot_unique (B := -c.D i) hε (hc.2.1 i) hr h.1 (by linarith) h.2

noncomputable def auxiliary (c : Coeff) (ε δ : ℝ) (u : Vec) : Vec :=
  fun i => u i * reflected c ε u i + δ

theorem auxiliary_smooth (c : Coeff) (ε : ℝ) :
    ContDiff ℝ ⊤ (fun p : ℝ × Vec => auxiliary c ε p.1 p.2) := by
  have hG : ContDiff ℝ ⊤ (fun p : ℝ × Vec => reflected c ε p.2) :=
    (reflected_smooth c).comp (contDiff_const.prodMk contDiff_snd)
  refine contDiff_pi.mpr fun i => ?_
  have coordC := contDiff_apply ℝ (fun _ : Species => ℝ) (n := ⊤) i
  exact ((coordC.comp contDiff_snd).mul (coordC.comp hG)).add contDiff_fst

private theorem global_small_reflected_box (c : Coeff) (hc : Strict c) {ε : ℝ} (he : 0 < ε) :
    ∃ R : Vec, Positive R ∧
      (∀ i, axisRoot c ε i < R i) ∧
      (∃ m : ℝ, 0 < m ∧ ∀ u ∈ ClosedBox R, ∀ i, u i = R i → reflected c ε u i ≤ -m) := by
  let S := 1 + ∑ i : Species, |axisRoot c ε i| + ∑ i : Species, (1 + c.A i + c.D i) / ε
  let T := S + (c.μ * S^2) / ε
  let R : Vec := ![S, S, T]
  have pos (i : Species) : 0 < (1 + c.A i + c.D i) / ε :=
    div_pos (by linarith [hc.2.1 i, hc.2.2.1 i]) he
  have hs0 : 0 ≤ ∑ i : Species, |axisRoot c ε i| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hs1 : 0 ≤ ∑ i : Species, (1 + c.A i + c.D i) / ε :=
    Finset.sum_nonneg fun i _ => (pos i).le
  have hS : 1 ≤ S := by dsimp [S]; linarith
  have hT : S ≤ T := le_add_of_nonneg_right (div_nonneg (mul_nonneg hc.1 (sq_nonneg S)) he.le)
  have ax (i : Species) : axisRoot c ε i < S := by
    have h := Finset.single_le_sum (f := fun j : Species => |axisRoot c ε j|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    dsimp [S]
    linarith [le_abs_self (axisRoot c ε i)]
  have bnd (i : Species) : 1 + c.A i + c.D i ≤ ε * S := by
    have a := Finset.single_le_sum (f := fun j : Species => (1 + c.A j + c.D j) / ε)
      (fun j _ => (pos j).le) (Finset.mem_univ i)
    have h : (1 + c.A i + c.D i) / ε ≤ S := by dsimp [S]; linarith
    simpa only [mul_comm] using (div_le_iff₀ he).mp h
  refine ⟨R, ?_, ?_, 1, zero_lt_one, ?_⟩
  · intro i
    have hs : 0 < S := by linarith
    have ht := hs.trans_le hT
    fin_cases i <;> assumption
  · intro i
    fin_cases i
    · exact ax 0
    · exact ax 1
    · exact (ax 2).trans_le hT
  · intro u hu i hi
    have hs := loss_sum_nonneg c hc (fun j => (hu j).1) i
    rw [hi] at hs
    rw [reflected_eq, hi]
    have hm (i : Species) (hi : i ≠ 2) : cross c u i = 0 := ite_eq_right hi
    have hi₁ (i : Species) : 1 ≤ R i := by
      fin_cases i
      · exact hS
      · exact hS
      · exact hS.trans hT
    have hdom (i : Species) (h : 1 + c.A i ≤ ε * R i - c.D i) :
        c.A i + c.D i * R i - ε * (R i)^2 ≤ -1 := by
      have hp := mul_le_mul_of_nonneg_right h ((hi₁ i).trans_lt' zero_lt_one).le
      have hp' := mul_le_mul_of_nonneg_left (hi₁ i) (show 0 ≤ 1 + c.A i by linarith [hc.2.1 i])
      linarith
    by_cases hlast : i = 2
    · subst i
      have hmul : ε * ((c.μ * S^2) / ε) = c.μ * S^2 := by field_simp
      have hb : 1 + c.A 2 + c.μ * S^2 ≤ ε * R 2 - c.D 2 := by
        change 1 + c.A 2 + c.μ * S^2 ≤ ε * T - c.D 2
        dsimp [T]
        linarith [bnd 2]
      have hv0 : u 0 ≤ S := (hu 0).2
      have hv1 : u 1 ≤ S := (hu 1).2
      have hμ : cross c u 2 ≤ c.μ * S^2 := by
        unfold cross
        simp only [ite_true, eq_self, mul_assoc, pow_two]
        exact mul_le_mul_of_nonneg_left (mul_le_mul hv0 hv1 (hu 1).1 (zero_le_one.trans hS)) hc.1
      have hg := mul_le_mul_of_nonneg_right hb (zero_le_one.trans (hi₁ 2))
      have hg' := mul_le_mul_of_nonneg_left (hi₁ 2)
        (show 0 ≤ 1 + c.A 2 + c.μ * S^2 by linarith [hc.2.1 2, mul_nonneg hc.1 (sq_nonneg S)])
      linarith
    · have e : R i = S := by fin_cases i <;> simp_all [R]
      have h := hdom i (by rw [e]; linarith [bnd i])
      rw [hm i hlast]
      linarith

private theorem auxiliary_inward (c : Coeff) (ε : ℝ) {R : Vec} (hR : Positive R)
    {m : ℝ} (hm : 0 < m)
    (hhigh : ∀ u ∈ ClosedBox R, ∀ i, u i = R i → reflected c ε u i ≤ -m) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), Inward R (auxiliary c ε δ) := by
  have h : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i, δ < R i * m := by
    refine eventually_all.2 fun i => ?_
    exact (eventually_lt_nhds (mul_pos (hR i) hm)).filter_mono nhdsWithin_le_nhds
  filter_upwards [h, self_mem_nhdsWithin] with δ hδ hpos
  intro u hu i
  constructor
  · intro e
    simpa [auxiliary, e] using hpos
  · intro e
    have h := mul_le_mul_of_nonneg_left (hhigh u hu i e) (hR i).le
    change u i * reflected c ε u i + δ < 0
    rw [e]
    linarith [hδ i]

def Saturated (c : Coeff) (ε : ℝ) (u : Vec) : Prop :=
  ∀ i, reflected c ε u i ≤ 0 ∧ u i * reflected c ε u i = 0

private theorem saturated_axes (c : Coeff) (hc : Strict c) {ε : ℝ} (hε : 0 < ε)
    (hface : ∀ u : Vec, (∀ l, 0 ≤ u l) →
      ∀ i j k : Species, i ≠ j → i ≠ k → j ≠ k → u k = 0 →
        reflected c ε u i = 0 → reflected c ε u j = 0 → 0 < reflected c ε u k)
    {u : Vec} (hu : ∀ i, 0 ≤ u i) (hno : ¬ Positive u) (hsat : Saturated c ε u) :
    ∃ i, u = axisPoint c ε i := by
  have hz (i : Species) (h : 0 < u i) : reflected c ε u i = 0 :=
    (mul_eq_zero.mp (hsat i).2).resolve_left h.ne'
  have one_axis (i : Species) (hi : 0 < u i) (hrest : ∀ j, j ≠ i → u j = 0) :
      u = axisPoint c ε i := by
    have hline : u = Pi.single i (u i) := by
      funext j
      by_cases h : j = i
      · subst j; simp
      · rw [Pi.single_eq_of_ne h, hrest j h]
    have hroots : u i = axisRoot c ε i := axis_root_unique c hc hε hi i
      (by rw [← hline]; exact hz i hi)
    conv_lhs => rw [hline]
    simp only [axisPoint, hroots]
  have hnot : u ≠ 0 := by
    intro h
    have e := (hsat 0).1
    rw [h, reflected_eq] at e
    apply (hc.2.1 0).not_ge
    simpa [cross] using e
  obtain ⟨i, hi⟩ : ∃ i, 0 < u i := by
    by_contra! h
    exact hnot (funext fun i => le_antisymm (h i) (hu i))
  obtain ⟨k, hk⟩ : ∃ k, u k = 0 := by
    by_contra! h
    exact hno (fun k => lt_of_le_of_ne (hu k) (h k).symm)
  have hik : i ≠ k := fun e => hi.ne' (e ▸ hk)
  refine ⟨i, one_axis i hi fun j hji => ?_⟩
  by_cases hjk : j = k
  · simpa [hjk] using hk
  · by_contra! hj
    have hjpos := lt_of_le_of_ne (hu j) hj.symm
    exact (hface u hu i j k hji.symm hik hjk hk (hz i hi) (hz j hjpos)).not_ge (hsat k).1

private theorem jac_row {F : Vec → Vec} {u : Vec} (hF : DifferentiableAt ℝ F u)
    (i j : Species) :
    jac F u i j = (fderiv ℝ (fun v => F v i) u) (Pi.single j 1) := by
  have p := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Species => ℝ) i).hasFDerivAt (x := F u)
  rw [show fderiv ℝ (fun v => F v i) u =
      (ContinuousLinearMap.proj i).comp (fderiv ℝ F u) from (p.comp u hF.hasFDerivAt).fderiv]
  rfl

private theorem axis_diag (c : Coeff) (ε r : ℝ) (i : Species) :
    jac (reflected c ε) (Pi.single i r) i i = c.D i - 2 * ε * r := by
  let f := reflected c ε
  let φ : ℝ → Vec := fun t => Pi.single i t
  have hu : HasDerivAt φ (Pi.single i 1) r := by
    have e : φ = fun t : ℝ => t • (Pi.single i 1 : Vec) := by
      funext t j
      by_cases h : j = i
      · subst j; simp [φ]
      · simp [φ, Pi.single_eq_of_ne h]
    rw [e]
    simpa using (hasDerivAt_id r).smul_const (Pi.single i 1 : Vec)
  have fC : Differentiable ℝ f :=
    ((reflected_smooth c).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  let P : Vec →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hr := (P.hasFDerivAt.comp (φ r) (fC (φ r)).hasFDerivAt).comp_hasDerivAt r hu
  have e := (show (fun t => f (φ t) i) = fun t => c.A i + c.D i*t - ε*t^2 from
    funext fun t => reflected_axis_self c ε t i)
  have hp : HasDerivAt (fun t => c.A i + c.D i*t - ε*t^2)
      (c.D i - 2 * ε * r) r := by
    convert (((hasDerivAt_id r).const_mul (c.D i)).const_add (c.A i)).sub
      (((hasDerivAt_id r).pow 2).const_mul ε) using 1
    · ext t; simp
    · norm_num; ring
  have hr' : HasDerivAt (fun t => f (φ t) i) (jac f (φ r) i i) r := hr
  rw [e] at hr'
  exact hr'.unique hp

private theorem auxiliary_jac (c : Coeff) (ε : ℝ) (u : Vec) (i j : Species) :
    jac (auxiliary c ε 0) u i j =
      u i * jac (reflected c ε) u i j + (if j = i then reflected c ε u i else 0) := by
  have hcAux : ContDiff ℝ ⊤ (auxiliary c ε 0) :=
    (auxiliary_smooth c ε).comp (contDiff_const.prodMk contDiff_id)
  have hcG : ContDiff ℝ ⊤ (reflected c ε) :=
    (reflected_smooth c).comp (contDiff_const.prodMk contDiff_id)
  have haux := hcAux.differentiable (by simp) u
  have hG := hcG.differentiable (by simp) u
  let P : Vec →L[ℝ] ℝ := ContinuousLinearMap.proj i
  rw [jac_row haux, jac_row hG]
  have h := (P.hasFDerivAt (x := u)).mul (P.hasFDerivAt.comp u hG.hasFDerivAt)
  have eF : (fun v => auxiliary c ε 0 v i) = (⇑P * ⇑P ∘ reflected c ε) := by
    funext v
    exact add_zero _
  rw [eF, h.fderiv, ← jac_row hG]
  simp only [add_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, Function.comp_apply, P, jac]
  by_cases he : j = i <;> simp [he]

theorem auxiliary_axis_det_neg (c : Coeff) (hc : Strict c) {ε : ℝ} (hε : 0 < ε)
    (i : Species) (hneg : ∀ j, i ≠ j → reflected c ε (axisPoint c ε i) j < 0) :
    detAt (auxiliary c ε 0) (axisPoint c ε i) < 0 := by
  have ⟨hr, hD, hzero⟩ := axisRoot_spec c hc hε i
  have hdiag : jac (auxiliary c ε 0) (axisPoint c ε i) i i < 0 := by
    rw [auxiliary_jac, ite_eq_left rfl, hzero, add_zero]
    change (Pi.single i (axisRoot c ε i) : Vec) i *
      jac (reflected c ε) (Pi.single i (axisRoot c ε i)) i i < 0
    rw [Pi.single_eq_same, axis_diag]
    refine mul_neg_of_pos_of_neg hr ?_
    linarith [mul_pos hε hr]
  have hoff (j k : Species) (hj : j ≠ i) :
      jac (auxiliary c ε 0) (axisPoint c ε i) j k =
      if k = j then reflected c ε (axisPoint c ε i) j else 0 := by
    rw [auxiliary_jac, axisPoint, Pi.single_eq_of_ne hj, zero_mul, zero_add]
  unfold detAt
  rw [Matrix.det_fin_three]
  fin_cases i
  · simp only [hoff 1 _ (by decide), hoff 2 _ (by decide), ite_true, eq_self] at *
    have h1 := hneg 1 (by decide)
    have h2 := hneg 2 (by decide)
    simpa using mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg hdiag h1) h2
  · simp only [hoff 0 _ (by decide), hoff 2 _ (by decide), ite_true, eq_self] at *
    have h0 := hneg 0 (by decide)
    have h2 := hneg 2 (by decide)
    simpa using mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg h0 hdiag) h2
  · simp only [hoff 0 _ (by decide), hoff 1 _ (by decide), ite_true, eq_self] at *
    have h0 := hneg 0 (by decide)
    have h1 := hneg 1 (by decide)
    simpa using mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg h0 h1) hdiag

section Continuation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem parameter_derivative (H : E × Vec → Vec) {p : E} {u : Vec}
    (hH : DifferentiableAt ℝ H (p, u)) :
    fderiv ℝ (fun v => H (p, v)) u =
      (fderiv ℝ H (p, u)).comp (ContinuousLinearMap.inr ℝ E Vec) := by
  have hl : HasFDerivAt (fun v : Vec => (p, v)) (ContinuousLinearMap.inr ℝ E Vec) u :=
    (hasFDerivAt_const p u).prodMk (hasFDerivAt_id u)
  exact (hH.hasFDerivAt.comp u hl).fderiv

private theorem detAt_matrix (J : Vec →L[ℝ] Vec) :
    (LinearMap.toMatrix' J.toLinearMap).det = Matrix.det
      (fun i j : Species => J (Pi.single j 1) i) := by
  apply congrArg Matrix.det
  ext i j
  rw [LinearMap.toMatrix'_apply]
  rfl

private theorem invertible_of_detAt (F : Vec → Vec) (u : Vec) (h : detAt F u ≠ 0) :
    (fderiv ℝ F u).IsInvertible := by
  let L := fderiv ℝ F u
  let J := LinearMap.toMatrix' L.toLinearMap
  have hj : IsUnit J.det := by
    apply isUnit_iff_ne_zero.mpr
    rw [detAt_matrix]
    exact h
  let : Invertible J := Matrix.invertibleOfIsUnitDet J hj
  let Q := (J.toLinearEquiv' inferInstance).toContinuousLinearEquiv
  refine ⟨Q, ?_⟩
  apply ContinuousLinearMap.ext
  intro v
  change Matrix.toLin' J v = L v
  simp [J]

/-- The determinant of the state derivative varies continuously with parameters and state. -/
theorem continuous_parameter_det {H : E × Vec → Vec} (h : ContDiff ℝ 1 H) :
    Continuous (fun p : E × Vec => detAt (fun u => H (p.1,u)) p.2) := by
  have hj : ∀ p : E × Vec, jac (fun u => H (p.1,u)) p.2 =
      fun i j => fderiv ℝ H p (0, Pi.single j 1) i := by
    intro ⟨p,u⟩
    ext i j
    simp only [jac, parameter_derivative H (h.differentiable one_ne_zero (p, u)),
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
  simp only [detAt, hj]
  apply Continuous.matrix_det
  exact continuous_pi fun i => continuous_pi fun j =>
    (continuous_apply i).comp ((h.continuous_fderiv (by simp)).clm_apply continuous_const)

/-- A regular root continues uniquely near its original state under parameter changes. -/
theorem implicit_root [CompleteSpace E] {H : E × Vec → Vec} (hH : ContDiff ℝ 1 H)
    {p : E} {u : Vec} (hzero : H (p, u) = 0) (hdet : detAt (fun v => H (p, v)) u ≠ 0) :
    ∃ ψ : E → Vec, Tendsto ψ (𝓝 p) (𝓝 u) ∧
      (∀ᶠ t in 𝓝 p, H (t,ψ t) = 0) ∧
      (∀ᶠ q : E × Vec in 𝓝 (p, u), H q = 0 ↔ ψ q.1 = q.2) := by
  have hC : ContDiffAt ℝ 1 H (p, u) := hH.contDiffAt
  have hi : ((fderiv ℝ H (p, u)).comp (ContinuousLinearMap.inr ℝ E Vec)).IsInvertible := by
    rw [← parameter_derivative H (hH.differentiable one_ne_zero (p, u))]
    exact invertible_of_detAt _ _ hdet
  let ψ := hC.implicitFunction one_ne_zero hi
  refine ⟨ψ, ?_, ?_, ?_⟩
  · simpa only [ψ, ContDiffAt.implicitFunction_def] using
      (hC.hasStrictFDerivAt_fderiv one_ne_zero).tendsto_implicitFunctionOfProdDomain hi
  · simpa only [hzero] using hC.eventually_apply_implicitFunction one_ne_zero hi
  · simpa only [hzero] using hC.eventually_apply_eq_iff_implicitFunction one_ne_zero hi

end Continuation

private theorem axis_branch (c : Coeff) (hc : Strict c) {ε : ℝ} (hε : 0 < ε)
    (i : Species) (habs : ∀ j, i ≠ j → reflected c ε (axisPoint c ε i) j < 0)
    {R : Vec} (hR : Positive R) (haxis : axisRoot c ε i < R i) :
    ∃ ψ : ℝ → Vec, ∃ V : Set Vec, IsOpen V ∧ axisPoint c ε i ∈ V ∧
      Tendsto ψ (𝓝 0) (𝓝 (axisPoint c ε i)) ∧
      (∀ᶠ δ in 𝓝[>] (0 : ℝ), ψ δ ∈ OpenBox R ∧ auxiliary c ε δ (ψ δ) = 0 ∧
        detAt (auxiliary c ε δ) (ψ δ) < 0 ∧
        ∀ u ∈ V, auxiliary c ε δ u = 0 → u = ψ δ) := by
  let p := axisPoint c ε i
  let H : ℝ × Vec → Vec := fun x => auxiliary c ε x.1 x.2
  have hC : ContDiff ℝ 1 H := (auxiliary_smooth c ε).of_le le_top
  have ⟨hr, _, hh⟩ := axisRoot_spec c hc hε i
  have hp : H (0,p) = 0 := by
    ext j
    change p j * reflected c ε p j + 0 = 0
    by_cases h : j = i
    · subst j; rw [hh, mul_zero, add_zero]
    · simp [p, axisPoint, Pi.single_eq_of_ne h]
  have hd := auxiliary_axis_det_neg c hc hε i habs
  obtain ⟨ψ, hψ, hzero, huniq⟩ := implicit_root hC hp hd.ne
  obtain ⟨U, hU, W, hW, hsub⟩ := mem_nhds_prod_iff.mp huniq
  obtain ⟨V, hVW, hV, hpV⟩ := mem_nhds_iff.mp hW
  refine ⟨ψ, V, hV, hpV, hψ, ?_⟩
  have hcont (j : Species) : Tendsto (fun δ => ψ δ j) (𝓝 0) (𝓝 (p j)) :=
    (continuous_apply j).continuousAt.tendsto.comp hψ
  have hpos : ∀ᶠ δ in 𝓝 (0 : ℝ), 0 < ψ δ i := by
    apply (hcont i).eventually
    apply eventually_gt_nhds
    simpa [p, axisPoint] using hr
  have hupper : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ j, ψ δ j < R j := by
    refine eventually_all.2 fun j => (hcont j).eventually (eventually_lt_nhds ?_)
    by_cases e : j = i
    · subst j; simpa [p, axisPoint] using haxis
    · simpa [p, axisPoint, Pi.single_eq_of_ne e] using hR j
  have habse : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ j, j ≠ i → reflected c ε (ψ δ) j < 0 := by
    refine eventually_all.2 fun j => ?_
    by_cases hj : j = i
    · exact Eventually.of_forall fun _ e => (e hj).elim
    · have cg : Continuous (fun u => reflected c ε u j) :=
        (continuous_apply j).comp ((reflected_smooth c).continuous.comp
          (continuous_const.prodMk continuous_id))
      have ht := (cg.continuousAt (x := p)).tendsto.comp hψ
      filter_upwards [ht.eventually (eventually_lt_nhds (habs j (Ne.symm hj)))] with δ hδ
      exact fun _ => hδ
  have hdet : ∀ᶠ δ in 𝓝 (0 : ℝ), detAt (auxiliary c ε δ) (ψ δ) < 0 := by
    have ht := (continuous_parameter_det hC).continuousAt.tendsto.comp (tendsto_id.prodMk_nhds hψ)
    exact ht.eventually (eventually_lt_nhds hd)
  have hinU : ∀ᶠ δ in 𝓝 (0 : ℝ), δ ∈ U := hU
  have ha : ∀ᶠ δ in 𝓝 (0 : ℝ), 0 < ψ δ i ∧ (∀ j, ψ δ j < R j) ∧
      (∀ j, j ≠ i → reflected c ε (ψ δ) j < 0) ∧
      H (δ, ψ δ) = 0 ∧ detAt (auxiliary c ε δ) (ψ δ) < 0 ∧ δ ∈ U := by
    filter_upwards [hpos, hupper, habse, hzero, hdet, hinU] with δ a b d e f g
    exact ⟨a,b,d,e,f,g⟩
  filter_upwards [ha.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with δ ha hδ
  obtain ⟨a,b,d,e,f,g⟩ := ha
  refine ⟨?_, e, f, ?_⟩
  · intro j
    refine ⟨?_, b j⟩
    by_cases hj : j = i
    · simpa [hj] using a
    · have hh : ψ δ j * reflected c ε (ψ δ) j + δ = 0 := congrFun e j
      have hprod : ψ δ j * reflected c ε (ψ δ) j < 0 := by
        have hδ' : 0 < δ := hδ
        linarith
      rcases mul_neg_iff.mp hprod with ee | ee
      · exact ee.1
      · exact ((d j hj).not_gt ee.2).elim
  · intro u hu hz
    have he : (δ, u) ∈ U ×ˢ W := ⟨g, hVW hu⟩
    exact ((hsub he).mp hz).symm

theorem reflected_small_positive_zero (D : DegreeFacts) (c : Coeff) (hc : Strict c)
    (hm : ∀ i u, MissingPoint c i u → 0 < field c u i) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ u, Positive u ∧ reflected c ε u = 0 := by
  classical
  filter_upwards [no_saturated_two_face c hc hm, axis_absent_negative c hc,
    self_mem_nhdsWithin] with ε hface habs hε
  have he : 0 < ε := hε
  obtain ⟨R, hR, haxis, m, hm', hhigh⟩ := global_small_reflected_box c hc he
  by_contra! hno
  let p := axisPoint c ε
  have branch (i : Species) := axis_branch c hc he i (habs i) hR (haxis i)
  choose ψ V hV hpV hψ hlocal using branch
  have inj : Function.Injective p := by
    intro i j hp
    by_contra! hn
    have e := congrFun hp i
    change (Pi.single i (axisRoot c ε i) : Vec) i = (Pi.single j (axisRoot c ε j) : Vec) i at e
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hn] at e
    exact (axisRoot_spec c hc he i).1.ne' e
  have hseparated : ∀ᶠ δ in 𝓝[>] (0 : ℝ), Function.Injective (fun i => ψ i δ) := by
    have ev : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ i j, i ≠ j → ψ i δ ≠ ψ j δ := by
      refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
      by_cases hij : i = j
      · exact Eventually.of_forall fun _ h => (h hij).elim
      · have ht := (hψ i).prodMk_nhds (hψ j)
        have he : (p i, p j) ∈ {x : Vec × Vec | x.1 ≠ x.2} := fun e => hij (inj e)
        have hh := ht.eventually
          ((isClosed_eq continuous_fst continuous_snd).isOpen_compl.mem_nhds he)
        filter_upwards [hh] with δ hδ
        exact fun _ => hδ
    filter_upwards [ev.filter_mono nhdsWithin_le_nhds] with δ h
    exact fun i j e => by by_contra! hh; exact h i j hh e
  let H : ℝ × Vec → Vec := fun v => auxiliary c ε v.1 v.2
  let B := {q : ℝ × Vec | H q = 0 ∧ (∀ i, reflected c ε q.2 i ≤ 0) ∧ ∀ i, q.2 ∉ V i}
  let Bad := {δ : ℝ | ∃ u ∈ ClosedBox R, (δ, u) ∈ B}
  have hB : IsClosed B := by
    have Gc (i : Species) : Continuous (fun u : Vec => reflected c ε u i) :=
      (continuous_apply i).comp ((reflected_smooth c).continuous.comp
        (continuous_const.prodMk continuous_id))
    have hC : Continuous H := (auxiliary_smooth c ε).continuous
    change IsClosed ({q | H q = 0} ∩ ({q : ℝ × Vec | ∀ i, reflected c ε q.2 i ≤ 0} ∩
      {q : ℝ × Vec | ∀ i, q.2 ∉ V i}))
    refine (isClosed_eq hC continuous_const).inter (IsClosed.inter ?_ ?_)
    · rw [show {q : ℝ × Vec | ∀ i, reflected c ε q.2 i ≤ 0} =
        ⋂ i : Species, {q | reflected c ε q.2 i ≤ 0} by ext q; simp]
      exact isClosed_iInter fun i => isClosed_le ((Gc i).comp continuous_snd) continuous_const
    · rw [show {q : ℝ × Vec | ∀ i, q.2 ∉ V i} =
        ⋂ i : Species, Prod.snd ⁻¹' (V i)ᶜ by ext q; simp]
      exact isClosed_iInter fun i => ((hV i).isClosed_compl).preimage continuous_snd
  have badC : IsClosed Bad := closed_parameter_image (closedBox_compact R) hB
  have h0 : (0 : ℝ) ∉ Bad := by
    rintro ⟨u, hu, hz, hG, hVbad⟩
    have hsat : Saturated c ε u := by
      intro i
      exact ⟨hG i, by simpa only [H, auxiliary, add_zero, Pi.zero_apply] using congrFun hz i⟩
    have hn : ¬ Positive u := by
      intro hpos
      exact hno u hpos (funext fun i =>
        (mul_eq_zero.mp (hsat i).2).resolve_left (hpos i).ne')
    obtain ⟨i, rfl⟩ := saturated_axes c hc he hface (fun i => (hu i).1) hn hsat
    exact hVbad i (hpV i)
  have hgood : ∀ᶠ δ in 𝓝 0, δ ∉ Bad := badC.isOpen_compl.mem_nhds h0
  have hevent (δ : ℝ) (hδ : 0 < δ) (hn : δ ∉ Bad) (iR : Inward R (auxiliary c ε δ))
      (hi : Function.Injective (fun i => ψ i δ))
      (hroots : ∀ i, ψ i δ ∈ OpenBox R ∧ auxiliary c ε δ (ψ i δ) = 0 ∧
          detAt (auxiliary c ε δ) (ψ i δ) < 0 ∧
          ∀ u ∈ V i, auxiliary c ε δ u = 0 → u = ψ i δ) : False := by
    let roots := Finset.univ.image (fun i => ψ i δ)
    let F := auxiliary c ε δ
    have hcomplete (u : Vec) : u ∈ roots ↔ u ∈ OpenBox R ∧ F u = 0 := by
      constructor
      · intro h
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
        exact ⟨(hroots i).1, (hroots i).2.1⟩
      · rintro ⟨hu,hz⟩
        have hb : u ∈ ClosedBox R := fun i => ⟨(hu i).1.le, (hu i).2.le⟩
        have hpos (i : Species) : reflected c ε u i < 0 := by
          have h := congrFun hz i
          change u i * reflected c ε u i + δ = 0 at h
          exact neg_of_mul_neg_right (by linarith : u i * reflected c ε u i < 0) (hu i).1.le
        by_contra hh
        apply hn
        refine ⟨u,hb,hz,fun i => (hpos i).le,fun i hv => hh ?_⟩
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ((hroots i).2.2.2 u hv hz).symm⟩
    have hcd : ContDiff ℝ 1 F :=
      ((auxiliary_smooth c ε).comp (contDiff_const.prodMk contDiff_id)).of_le le_top
    have hdet (u : Vec) (hu : u ∈ roots) : detAt F u < 0 := by
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
      exact (hroots i).2.2.1
    have sumEq := D.regular_sum (OpenBox R) F roots (openBox_open R)
      (openBox_closure_compact R) hcd (boundary_nonzero iR) hcomplete (fun u hu => (hdet u hu).ne)
    have hsum : ∑ u ∈ roots, index F u = -3 := by
      have ei : ∀ u ∈ roots, index F u = -1 := fun u hu => ite_eq_left (hdet u hu)
      rw [Finset.sum_congr rfl ei, Finset.sum_const, nsmul_eq_mul]
      have cr : roots.card = 3 := by
        simp [roots, Finset.card_image_of_injective _ hi]
      norm_num [cr]
    rw [degree_inward D hR hcd.continuous iR, hsum] at sumEq
    norm_num at sumEq
  have hf : ∀ᶠ δ in 𝓝[>] (0 : ℝ), False := by
    filter_upwards [hgood.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
      auxiliary_inward c ε hR hm' hhigh, hseparated, eventually_all.2 hlocal] with δ a b d e f
    exact hevent δ b a d e f
  exact hf.exists.choose_spec

theorem all_negative_zero (D : DegreeFacts) (c : Coeff) (hc : Strict c) (hreg : RegularData c)
    (hm : ∀ i u, MissingPoint c i u → 0 < field c u i) :
    ∃ u, (∀ i, u i < 0) ∧ field c u = 0 := by
  let K := ClosedBox (fun _ => reflectedBound c)
  let S : Set (ℝ × Vec) := {q | reflected c q.1 q.2 = 0}
  let E : Set ℝ := {ε | ∃ u ∈ K, (ε,u) ∈ S}
  have hclosed : IsClosed E := closed_parameter_image (closedBox_compact _)
    (isClosed_eq (reflected_smooth c).continuous continuous_const)
  have hₑ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ E := by
    filter_upwards [reflected_small_positive_zero D c hc hm, self_mem_nhdsWithin] with ε he hε
    obtain ⟨u, hp, hz⟩ := he
    exact ⟨u, reflected_zero_bound c hc (le_of_lt hε) (fun i => (hp i).le) hz, hz⟩
  have h₀ : (0 : ℝ) ∈ E := by
    by_contra h0
    have he : ∀ᶠ ε in 𝓝 (0 : ℝ), ε ∉ E := hclosed.isOpen_compl.mem_nhds h0
    have hf : ∀ᶠ ε in 𝓝[>] (0 : ℝ), False := by
      filter_upwards [hₑ, he.filter_mono nhdsWithin_le_nhds] with x h1 h2
      exact h2 h1
    exact hf.exists.choose_spec
  obtain ⟨u, hu, hz⟩ := h₀
  have hf : field c (-u) = 0 := by
    ext i
    simpa [S, reflected] using congrFun hz i
  refine ⟨-u, fun i => ?_, hf⟩
  have hnz := (hreg (-u) hf).1 i
  apply neg_lt_zero.mpr (lt_of_le_of_ne (hu i).1 ?_)
  intro h
  apply hnz
  change -u i = 0
  rw [← h, neg_zero]

theorem exterior_zero (D : DegreeFacts) (c : Coeff) (hc : Strict c) (hreg : RegularData c) :
    ∃ u, field c u = 0 ∧ ¬ Positive u := by
  classical
  by_cases hneg : ∃ i u, MissingPoint c i u ∧ field c u i < 0
  · obtain ⟨i, u, hu, hn⟩ := hneg
    obtain ⟨v, _, hv, hzero⟩ := mixed_sign_zero c hc hu hn
    obtain ⟨j, hj⟩ : ∃ j : Species, j ≠ i := by
      fin_cases i
      · exact ⟨1, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
    exact ⟨v, hzero, fun hp => (hv j hj).not_gt (hp j)⟩
  · have hm (i : Species) (u : Vec) (hu : MissingPoint c i u) : 0 < field c u i := by
      have hn : 0 ≤ field c u i := le_of_not_gt fun h => hneg ⟨i,u,hu,h⟩
      refine lt_of_le_of_ne hn fun h => ?_
      have hz : field c u = 0 := by
        ext j
        by_cases hji : j = i
        · subst j; exact h.symm
        · exact (hu.2 j hji).2
      exact ((hreg u hz).1 i) hu.1
    obtain ⟨u, hn, hz⟩ := all_negative_zero D c hc hreg hm
    exact ⟨u, hz, fun hp => (hn 0).not_gt (hp 0)⟩

/-- The upper bound and negative-index bound for strictly positive ordinary
coefficients with every real zero regular and in the real torus. -/
theorem count_regular (D : DegreeFacts) (bkk : SevenMonomialBound)
    (c : Coeff) (hc : Strict c) (hreg : RegularData c) :
    {u | Positive u ∧ field c u = 0}.encard ≤ 3 ∧
    {u | Positive u ∧ field c u = 0 ∧ detAt (field c) u < 0}.encard ≤ 2 :=
  count_regular_with_exterior D bkk c hc hreg (exterior_zero D c hc hreg)

section Sard

open MeasureTheory

private noncomputable def dropCoordinate (i : Species) : Vec →L[ℝ] Vec :=
  ContinuousLinearMap.pi fun j => if j = i then 0 else ContinuousLinearMap.proj j

private theorem dropCoordinate_apply (i j : Species) (u : Vec) :
    dropCoordinate i u j = if j = i then 0 else u j := by
  classical
  by_cases h : j = i <;> simp [dropCoordinate, h]

private theorem fderiv_det_of_onto {F : Vec → Vec} {u : Vec}
    (h : Function.Surjective (fderiv ℝ F u)) : detAt F u ≠ 0 := by
  let L := (fderiv ℝ F u).toLinearMap
  have hL : Function.Surjective L := h
  let E := LinearEquiv.ofBijective L ⟨LinearMap.injective_iff_surjective.mpr hL, hL⟩
  have he := E.isUnit_det'
  change IsUnit (LinearMap.det L) at he
  rw [← Matrix.toLin'_toMatrix' L, LinearMap.det_toLin'] at he
  exact (detAt_matrix (fderiv ℝ F u) ▸ he).ne_zero

private theorem plane_image_null (sard : SardFacts) (F : Vec → Vec)
    (hF : ContDiff ℝ ⊤ F) (i : Species) :
    volume (F '' {u | u i = 0}) = 0 := by
  let P := dropCoordinate i
  let g : Vec → Vec := fun u => F (P u)
  have hg : ContDiff ℝ ⊤ g := hF.comp P.contDiff
  have hs : ∀ u, ¬ Function.Surjective (fderiv ℝ g u) := by
    intro u h
    have he : fderiv ℝ g u = (fderiv ℝ F (P u)).comp P :=
      (((hF.differentiable (by simp)) (P u)).hasFDerivAt.comp u P.hasFDerivAt).fderiv
    rw [he] at h
    let L := ((fderiv ℝ F (P u)).comp P).toLinearMap
    have hi : Function.Injective L := LinearMap.injective_iff_surjective.mpr h
    have almost : P (Pi.single i 1) = P 0 := by
      ext j
      by_cases e : j = i <;> simp [P, dropCoordinate_apply, e, Pi.single_eq_of_ne]
    have hem := hi (congrArg (fderiv ℝ F (P u)) almost)
    exact (show (1 : ℝ) ≠ 0 by norm_num) (by simpa using congrFun hem i)
  apply measure_mono_null _ (sard 3 Set.univ g isOpen_univ hg.contDiffOn)
  rintro y ⟨u, hu, rfl⟩
  have hp : P u = u := by
    ext j
    by_cases h : j = i
    · subst j; simpa [P, dropCoordinate_apply] using hu.symm
    · simp [P, dropCoordinate_apply, h]
  exact ⟨u, ⟨Set.mem_univ u, hs u⟩, congrArg F hp⟩

/-- In every neighborhood of a proposed constant shift there is a shift for
which all real zeros are regular and lie off the coordinate planes. -/
private theorem regular_shift (sard : SardFacts) (F : Vec → Vec) (hF : ContDiff ℝ ⊤ F)
    {U : Set Vec} (hU : U ∈ 𝓝 (0 : Vec)) :
    ∃ b ∈ U, ∀ u, F u = b → Torus u ∧ detAt F u ≠ 0 := by
  let C := F '' {u : Vec | u ∈ Set.univ ∧ ¬ Function.Surjective (fderiv ℝ F u)}
  let B := C ∪ ⋃ i : Species, F '' {u | u i = 0}
  have hB : volume B = 0 := measure_union_null (sard 3 Set.univ F isOpen_univ hF.contDiffOn)
    (measure_iUnion_null fun i => plane_image_null sard F hF i)
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU
  have hb : ∃ b ∈ Metric.ball (0 : Vec) r, b ∉ B := by
    by_contra! e
    have hf := measure_mono_null e hB
    rw [Real.volume_pi_ball (0 : Vec) hr] at hf
    have hh : 0 < ENNReal.ofReal ((2*r) ^ Fintype.card Species) := by positivity
    exact hh.ne' hf
  obtain ⟨b, hb, hbad⟩ := hb
  refine ⟨b, hrU hb, fun u hu => ⟨?_, ?_⟩⟩
  · intro i hi
    exact hbad (Or.inr (Set.mem_iUnion.mpr ⟨i, u, hi, hu⟩))
  · apply fderiv_det_of_onto
    by_contra hn
    exact hbad (Or.inl ⟨u, ⟨Set.mem_univ _, hn⟩, hu⟩)

end Sard

/-- The first parameter fills ordinary coefficients, and the second varies
the constants. The cross coefficient is held fixed. -/
def fill (c : Coeff) (ε : ℝ) (b : Vec) : Coeff where
  A i := c.A i + ε - b i
  D i := c.D i + ε
  P i j := c.P i j + ε
  K i j := c.K i j + ε
  μ := c.μ

theorem fill_zero (c : Coeff) : fill c 0 0 = c := by
  cases c
  simp [fill]

theorem field_fill_smooth (c : Coeff) :
    ContDiff ℝ ⊤ (fun q : (ℝ × Vec) × Vec => field (fill c q.1.1 q.1.2) q.2) := by
  apply contDiff_pi.mpr
  intro i
  have ci (i : Species) : ContDiff ℝ ⊤ (fun q : (ℝ × Vec) × Vec => q.2 i) :=
    (contDiff_apply ℝ (fun _ : Species => ℝ) i).comp contDiff_snd
  have bi : ContDiff ℝ ⊤ (fun q : (ℝ × Vec) × Vec => q.1.2 i) :=
    (contDiff_apply ℝ (fun _ : Species => ℝ) i).comp (contDiff_snd.comp contDiff_fst)
  have ep : ContDiff ℝ ⊤ (fun q : (ℝ × Vec) × Vec => q.1.1) :=
    contDiff_fst.comp contDiff_fst
  unfold field fill cross
  refine ((((contDiff_const.add ep).sub bi).sub
    ((contDiff_const.add ep).mul (ci i))).add ?_).add ?_
  · apply ContDiff.sum
    intro j _
    exact ((contDiff_const.add ep).sub ((contDiff_const.add ep).mul (ci i))).mul (ci j)
  · split
    · exact (contDiff_const.mul (ci 0)).mul (ci 1)
    · exact contDiff_const

private theorem fill_shift (c : Coeff) (ε : ℝ) (b : Vec) :
    field (fill c ε b) = fun u => field (fill c ε 0) u - b := by
  funext u i
  simp [field, fill, cross]
  ring

theorem exists_regular_fill (sard : SardFacts) (c : Coeff) (hc : Nonnegative c)
    {U : Set (ℝ × Vec)} (hU : U ∈ 𝓝 (0 : ℝ × Vec)) :
    ∃ (ε : ℝ) (b : Vec), (ε,b) ∈ U ∧ Strict (fill c ε b) ∧ RegularData (fill c ε b) := by
  obtain ⟨I,hI,J,hJ,hprod⟩ := mem_nhds_prod_iff.mp hU
  have hne : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ I ∧ 0 < ε := by
    have ii : ∀ᶠ ε in 𝓝 (0 : ℝ), ε ∈ I := hI
    filter_upwards [ii.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with ε ha hb
    exact ⟨ha,hb⟩
  obtain ⟨ε, hεI, hε⟩ := hne.exists
  let V : Set Vec := J ∩ {b | ∀ j, b j < ε}
  have hV : V ∈ 𝓝 (0 : Vec) := by
    apply inter_mem hJ
    refine eventually_all.2 fun i => ?_
    exact (continuous_apply i).continuousAt.eventually (eventually_lt_nhds hε)
  obtain ⟨b, hb, hreg⟩ := regular_shift sard _ (field_smooth (fill c ε 0)) hV
  refine ⟨ε,b,hprod ⟨hεI, hb.1⟩, ⟨hc.1, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i
    have e := hb.2 i
    simp only [fill]
    linarith [hc.2.1 i]
  · exact fun i => add_pos_of_nonneg_of_pos (hc.2.2.1 i) hε
  · exact fun i j hij => add_pos_of_nonneg_of_pos (hc.2.2.2.1 i j hij) hε
  · exact fun i j hij => add_pos_of_nonneg_of_pos (hc.2.2.2.2 i j hij) hε
  · intro u hu
    rw [fill_shift, sub_eq_zero] at hu
    obtain ⟨ht, hd⟩ := hreg u hu
    refine ⟨ht, ?_⟩
    rw [fill_shift]
    have he : jac (fun v => field (fill c ε 0) v - b) u = jac (field (fill c ε 0)) u := by
      unfold jac
      rw [fderiv_sub_const]
    rwa [detAt, he]

/-- Simultaneous persistence of a finite set of regular positive zeros under
filling and changing the constants. The continued zeros remain distinct. -/
private theorem persist_finite (c : Coeff) (s : Finset Vec)
    (hs : ∀ u ∈ s, Positive u ∧ field c u = 0 ∧ detAt (field c) u ≠ 0) :
    ∀ᶠ p in 𝓝 (0 : ℝ × Vec), ∃ ψ : s → Vec, Function.Injective ψ ∧
      ∀ u, Positive (ψ u) ∧ field (fill c p.1 p.2) (ψ u) = 0 := by
  let H := fun q : (ℝ × Vec) × Vec => field (fill c q.1.1 q.1.2) q.2
  have hH : ContDiff ℝ 1 H := (field_fill_smooth c).of_le le_top
  have h₀ : (fun u => H ((0 : ℝ × Vec),u)) = field c := by
    funext u
    change field (fill c 0 0) u = _
    rw [fill_zero]
  have ht (u : s) := implicit_root hH
    (show H (0, (u : Vec)) = 0 by
      rw [show H (0, (u : Vec)) = field c u from congrFun h₀ u]
      exact (hs u u.property).2.1)
    (show detAt (fun v => H (0,v)) (u : Vec) ≠ 0 by rw [h₀]; exact (hs u u.property).2.2)
  choose ψ tψ hzero _ using ht
  have hpos : ∀ᶠ p in 𝓝 (0 : ℝ × Vec), ∀ u : s, Positive (ψ u p) := by
    refine eventually_all.2 fun u => eventually_all.2 fun i => ?_
    exact ((continuous_apply i).continuousAt.tendsto.comp (tψ u)).eventually
      (eventually_gt_nhds ((hs u u.property).1 i))
  have hinj : ∀ᶠ p in 𝓝 (0 : ℝ × Vec), ∀ u v : s, u ≠ v → ψ u p ≠ ψ v p := by
    refine eventually_all.2 fun u => eventually_all.2 fun v => ?_
    by_cases e : u = v
    · exact Eventually.of_forall fun _ hn => (hn e).elim
    · have euv : (↑u,↑v) ∈ {q : Vec × Vec | q.1 ≠ q.2} := fun h => e (Subtype.ext h)
      have ht := (tψ u).prodMk_nhds (tψ v)
      have he := (isClosed_eq continuous_fst continuous_snd).isOpen_compl.mem_nhds euv
      filter_upwards [ht.eventually he] with p hp
      exact fun _ => hp
  filter_upwards [hpos, hinj, eventually_all.2 hzero] with p hp hi hz
  exact ⟨fun u => ψ u p, fun u v e => by by_contra h; exact hi u v h e, fun u => ⟨hp u,hz u⟩⟩

/-- The upper bound in Theorem 1.4, in the coefficient form of `eq:lowmixed`.
It applies to any finite selection of nondegenerate positive zeros, including
when the original field has singular zeros or positive-dimensional components. -/
theorem at_most_three_nondegenerate (D : DegreeFacts) (sard : SardFacts)
    (bkk : SevenMonomialBound) (c : Coeff) (hc : Nonnegative c) (s : Finset Vec)
    (hs : ∀ u ∈ s, Positive u ∧ field c u = 0 ∧ detAt (field c) u ≠ 0) :
    s.card ≤ 3 := by
  classical
  have hU := persist_finite c s hs
  obtain ⟨ε,b,hp,hstrict,hreg⟩ := exists_regular_fill sard c hc hU
  obtain ⟨ψ,hinj,hψ⟩ := hp
  let S := Finset.univ.image ψ
  have hsub : (S : Set Vec) ⊆ {u | Positive u ∧ field (fill c ε b) u = 0} := by
    intro u hu
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hu
    exact hψ v
  have hle := (Set.encard_le_encard hsub).trans (count_regular D bkk _ hstrict hreg).1
  have hs' : S.card = s.card := by simp [S, Finset.card_image_of_injective _ hinj]
  rw [Set.encard_coe_eq_coe_finsetCard, hs'] at hle
  exact_mod_cast hle

section Alignment

def singletonReactant (i : Species) : Reactant := ![1,2,3] i

def pairReactant (i j : Species) : Reactant :=
  (![![0,4,5], ![4,0,6], ![5,6,0]] : Species → Species → Reactant) i j

def coeff21ToLowMixed (p : Coeff21) : Coeff where
  A i := p.coeff i 0
  D i := p.coeff i (singletonReactant i)
  P i j := p.coeff i (singletonReactant j)
  K i j := p.coeff i (pairReactant i j)
  μ := row p 2 3

theorem coeff21ToLowMixed_nonnegative (p : Coeff21) :
    Nonnegative (coeff21ToLowMixed p) :=
  ⟨p.nonneg _ _, fun _ => p.nonneg _ _, fun _ => p.nonneg _ _,
    fun _ _ _ => p.nonneg _ _, fun _ _ _ => p.nonneg _ _⟩

theorem field_alignment (p : Coeff21) (h0 : row p 0 3 = 0) (h1 : row p 1 3 = 0)
    (u : Vec) (i : Species) :
    field (coeff21ToLowMixed p) u i = coord (f21 p (fromCoords u)) i := by
  have e0 : Finset.univ.erase (0 : Species) = {1, 2} := by decide
  have e1 : Finset.univ.erase (1 : Species) = {0, 2} := by decide
  have e2 : Finset.univ.erase (2 : Species) = {0, 1} := by decide
  unfold fromCoords
  rw [f21_eq_rows]
  simp only [row, rowReactant] at h0 h1
  fin_cases i <;>
    simp [field, cross, coeff21ToLowMixed, singletonReactant, pairReactant, e0, e1, e2,
      coord, rowEval, numerator, denominator, row, rowReactant] <;>
    simp_all <;> ring

private theorem jac_alignment (p : Coeff21) (h0 : row p 0 3 = 0) (h1 : row p 1 3 = 0)
    (u : Vec) : jac (field (coeff21ToLowMixed p)) u = J21 p (fromCoords u) := by
  ext i j
  let F := field (coeff21ToLowMixed p)
  let φ (t : ℝ) := u + (t - u j) • (Pi.single j 1 : Vec)
  have hput (t : ℝ) : φ t = Function.update u j t := by
    funext k
    by_cases h : k = j
    · subst k; simp [φ]
    · simp [φ, h]
  have hp : φ (u j) = u := by simp [φ]
  have hc : HasDerivAt φ (Pi.single j 1) (u j) := by
    simpa only [φ, id_eq, one_smul] using
      (((hasDerivAt_id (u j)).sub_const (u j)).smul_const (Pi.single j 1 : Vec)).const_add u
  have hF := ((field_smooth (coeff21ToLowMixed p)).differentiable (by simp)) u
  let P : Vec →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hD : HasDerivAt (fun t => F (φ t) i) (jac F u i j) (u j) := by
    have hdf : HasFDerivAt F (fderiv ℝ F u) (φ (u j)) := by rw [hp]; exact hF.hasFDerivAt
    exact (P.hasFDerivAt.comp (φ (u j)) hdf).comp_hasDerivAt (u j) hc
  have hcomp : (fun t => F (φ t) i) =
      fun t => coord (f21 p (slice (fromCoords u) j t)) i := by
    funext t
    rw [show F (φ t) i = _ from field_alignment p h0 h1 _ _, hput]
    have he : coord (fromCoords u) = u := funext (coord_fromCoords u)
    rw [slice, he]
  rw [hcomp] at hD
  exact hD.unique (by simpa only [coord_fromCoords] using J21_hasDerivAt p (fromCoords u) i j)

private theorem canonical_count (D : DegreeFacts) (sard : SardFacts) (bkk : SevenMonomialBound)
    (p : Coeff21) (h0 : row p 0 3 = 0) (h1 : row p 1 3 = 0)
    (s : Finset State) (hs : ∀ u ∈ s, IsNondegeneratePosSS21 p u) :
    s.card ≤ 3 := by
  classical
  let S := s.image coord
  have ih : Function.Injective coord := fun _ _ h => state_ext (congrFun h)
  have hh := at_most_three_nondegenerate D sard bkk (coeff21ToLowMixed p)
    (coeff21ToLowMixed_nonnegative p) S
  have hS : ∀ v ∈ S, Positive v ∧ field (coeff21ToLowMixed p) v = 0 ∧
      detAt (field (coeff21ToLowMixed p)) v ≠ 0 := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨⟨hpu, hzero⟩, hdet⟩ := hs u hu
    refine ⟨(positive_iff_coord u).mp hpu, ?_, ?_⟩
    · ext i
      rw [field_alignment p h0 h1, fromCoords_coord, hzero]
      fin_cases i <;> rfl
    · rw [detAt, jac_alignment p h0 h1, fromCoords_coord]
      exact hdet
  simpa [S, Finset.card_image_of_injective _ ih] using hh hS

private theorem crossReactant_relabel (σ : Equiv.Perm Species) (i : Species) :
    relabelReactant σ (rowReactant i 3) = rowReactant (σ i) 3 := by
  have hbit (j k : Species) : present (reactantComplex (rowReactant j 3)) k =
      decide (k ≠ j) := by fin_cases j <;> fin_cases k <;> decide
  apply reactantAsComplex.injective
  apply Subtype.ext
  apply complexBits.injective
  funext j
  change present (reactantComplex (relabelReactant σ (rowReactant i 3))) j =
    present (reactantComplex (rowReactant (σ i) 3)) j
  rw [relabelReactant_complex, relabelComplex_present, hbit, hbit]
  simp only [ne_eq, σ.symm_apply_eq]

private theorem coeff_relabel (σ : Equiv.Perm Species) (κ : StdReaction → ℝ)
    (hκ : ∀ e, 0 ≤ κ e) (i : Species) (r : Reactant) :
    (coeffOfRates (relabelRates σ κ) (fun _ => hκ _)).coeff (σ i) (relabelReactant σ r) =
      (coeffOfRates κ hκ).coeff i r := by
  classical
  have hc (e : StdReaction) : contributes (relabelReaction σ e) (σ i) (relabelReactant σ r) ↔
      contributes e i r := by
    change (relabelReactant σ e.val.1 = relabelReactant σ r ∧
      present (relabelComplex σ e.val.2) (σ i) ≠ consumes (σ i) (relabelReactant σ r)) ↔ _
    simp [contributes, consumes]
  change (∑ e : StdReaction, if contributes e (σ i) (relabelReactant σ r)
    then relabelRates σ κ e else 0) = _
  rw [← Equiv.sum_comp (relabelReaction σ)]
  simp [relabelRates, hc, coeffOfRates]

theorem cross_relabel (σ : Equiv.Perm Species) (κ : StdReaction → ℝ)
    (hκ : ∀ e, 0 ≤ κ e) (i : Species) :
    row (coeffOfRates (relabelRates σ κ) (fun _ => hκ _)) (σ i) 3 =
      row (coeffOfRates κ hκ) i 3 := by
  rw [row, ← crossReactant_relabel σ i]
  exact coeff_relabel σ κ hκ i _

/-- Active cross terms are counted after grouping reactions by source and
species, so multiple reactions contributing to the same monomial count once. -/
def AtMostOneCross (p : Coeff21) : Prop :=
  ∀ i j, 0 < row p i 3 → 0 < row p j 3 → i = j

theorem at_most_one_cross_iff_card (p : Coeff21) :
    AtMostOneCross p ↔ (Finset.univ.filter fun i : Species => 0 < row p i 3).card ≤ 1 := by
  simp only [Finset.card_le_one, Finset.mem_filter, Finset.mem_univ, true_and, AtMostOneCross]
  exact ⟨fun h i hi j hj => h i j hi hj, fun h i j hi hj => h i hi j hj⟩

/-- Theorem 1.4 upper bound in physical mass-action coordinates. Zero rates
encode omitted reactions. The statement covers both universes by inclusion. -/
theorem at_most_three_physical (D : DegreeFacts) (sard : SardFacts) (bkk : SevenMonomialBound)
    (κ : StdReaction → ℝ) (hκ : ∀ e, 0 ≤ κ e)
    (hcross : AtMostOneCross (coeffOfRates κ hκ))
    (s : Finset State) (hs : ∀ u ∈ s, IsNondegeneratePosSS κ u) :
    s.card ≤ 3 := by
  classical
  have choose_perm : ∃ σ : Equiv.Perm Species,
      ∀ j, j ≠ 2 → row (coeffOfRates (relabelRates σ κ) (fun _ => hκ _)) j 3 = 0 := by
    by_cases ha : ∃ i, 0 < row (coeffOfRates κ hκ) i 3
    · obtain ⟨i, hi⟩ := ha
      let σ := Equiv.swap i (2 : Species)
      refine ⟨σ, fun j hj => ?_⟩
      have hrel := cross_relabel σ κ hκ (σ.symm j)
      rw [σ.apply_symm_apply] at hrel
      rw [hrel]
      refine le_antisymm (le_of_not_gt fun h => hj ?_) ((coeffOfRates κ hκ).nonneg _ _)
      have e := hcross _ _ h hi
      simpa [σ] using congrArg σ e
    · let σ := Equiv.refl Species
      refine ⟨σ, fun j _ => ?_⟩
      rw [show j = σ j from rfl, cross_relabel]
      exact le_antisymm (le_of_not_gt fun h => ha ⟨j,h⟩) ((coeffOfRates κ hκ).nonneg _ _)
  obtain ⟨σ, hσ⟩ := choose_perm
  let κ' := relabelRates σ κ
  let p := coeffOfRates κ' (fun _ => hκ _)
  let S := s.image (relabelState σ)
  have hS : ∀ u ∈ S, IsNondegeneratePosSS21 p u := by
    intro u hu
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hu
    have h := (relabel_nondegenerate_steady_state σ κ v).mpr (hs v hv)
    have hagree := coeffOfRates_agrees κ' (fun _ => hκ _)
    simpa only [IsNondegeneratePosSS21, IsPosSS21, detJ21, p, hagree.1, hagree.2,
      detJ_f, IsNondegeneratePosSS, and_assoc, κ'] using h
  have hh := canonical_count D sard bkk p (hσ 0 (by decide)) (hσ 1 (by decide)) S hS
  simpa [S, Finset.card_image_of_injective _ (relabelState_injective σ)] using hh

/-- Extended cardinality states the physical bound without a finiteness assumption. -/
theorem physical_encard_le_three (D : DegreeFacts) (sard : SardFacts) (bkk : SevenMonomialBound)
    (κ : StdReaction → ℝ) (hκ : ∀ e, 0 ≤ κ e)
    (hcross : AtMostOneCross (coeffOfRates κ hκ)) :
    {u | IsNondegeneratePosSS κ u}.encard ≤ 3 := by
  classical
  by_contra! h
  have h4 : (4 : ℕ∞) ≤ {u | IsNondegeneratePosSS κ u}.encard := by
    let C := {u | IsNondegeneratePosSS κ u}.encard
    change (3 : ℕ∞) < C at h
    change (4 : ℕ∞) ≤ C
    by_cases e : C = ⊤
    · rw [e]; exact le_top
    · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp e
      rw [← hn] at h ⊢
      exact_mod_cast (show 4 ≤ n from Nat.succ_le_iff.mpr (by exact_mod_cast h))
  obtain ⟨T, hT, hcard⟩ := Set.exists_subset_encard_eq h4
  have hfin : T.Finite := Set.finite_of_encard_eq_coe (show T.encard = (4 : ℕ) from hcard)
  have hbound := at_most_three_physical D sard bkk κ hκ hcross hfin.toFinset
    (fun u hu => hT (hfin.mem_toFinset.mp hu))
  have hcount : hfin.toFinset.card = 4 := by
    exact_mod_cast (hfin.encard_eq_coe_toFinset_card.symm.trans hcard)
  omega

end Alignment


end ZeroOneCRNT.LowMixed
