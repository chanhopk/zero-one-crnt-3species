module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

set_option linter.style.header false

/-!
# Geometry of a fixed-coordinate Segre fiber

At a fixed projected coordinate, the three equations are a matrix applied to
`(1,u,v,uv)`. The results here concern this single fiber. The vanishing order
of a polynomial eliminant as the projected coordinate varies is a separate
step.
-/

@[expose] public section

namespace ZeroOneCRNT.SegreFiber

open scoped Matrix BigOperators

/-- The affine chart of the Segre quadric with first coordinate 1. -/
def lift (a : ℝ × ℝ) : Fin 4 → ℝ := ![1, a.1, a.2, a.1 * a.2]

def affineLine (a b : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  ((1 - t) * a.1 + t * b.1, (1 - t) * a.2 + t * b.2)

/-- In this chart, a ruling of the quadric fixes one of the two coordinates. -/
def SameRuling (a b : ℝ × ℝ) : Prop := a.1 = b.1 ∨ a.2 = b.2

private theorem affineLine_remainder (a b : ℝ × ℝ) (t : ℝ) :
    (affineLine a b t).1 * (affineLine a b t).2 -
      ((1 - t) * (a.1 * a.2) + t * (b.1 * b.2)) =
        t * (t - 1) * (b.1 - a.1) * (b.2 - a.2) := by
  unfold affineLine
  ring

/-- If the two endpoints lie on a ruling, their entire lifted affine line
lies in the quadric. -/
theorem lift_affineLine {a b : ℝ × ℝ} (hab : SameRuling a b) (t : ℝ) :
    lift (affineLine a b t) = (1 - t) • lift a + t • lift b := by
  have hprod : (b.1 - a.1) * (b.2 - a.2) = 0 := by
    rcases hab with hx | hy
    · rw [hx, sub_self, zero_mul]
    · rw [hy, sub_self, mul_zero]
  have hrem := affineLine_remainder a b t
  funext i
  fin_cases i
  · change (1 : ℝ) = (1 - t) * 1 + t * 1
    ring
  · rfl
  · rfl
  · change (affineLine a b t).1 * (affineLine a b t).2 =
      (1 - t) * (a.1 * a.2) + t * (b.1 * b.2)
    linear_combination hrem + t * (t - 1) * hprod

/-- The first coordinate of each lift is 1, so a linear dependence between
two lifts would identify both original coordinates. -/
theorem two_lifts_independent {a b : ℝ × ℝ} (hab : a ≠ b) :
    LinearIndependent ℝ (lift ∘ ![a, b]) := by
  apply Fintype.linearIndependent_iff.mpr
  intro g hsum i
  have hrel (j : Fin 4) : g 0 * lift a j + g 1 * lift b j = 0 := by
    simpa [Fin.sum_univ_succ, smul_eq_mul] using congrFun hsum j
  have h0 : g 0 + g 1 = 0 := by simpa [lift] using hrel 0
  have h1 : g 0 * a.1 + g 1 * b.1 = 0 := hrel 1
  have h2 : g 0 * a.2 + g 1 * b.2 = 0 := hrel 2
  have hx : g 0 * (a.1 - b.1) = 0 := by linear_combination h1 - b.1 * h0
  have hy : g 0 * (a.2 - b.2) = 0 := by linear_combination h2 - b.2 * h0
  have hg0 : g 0 = 0 := by
    by_contra hne
    exact hab (Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hne))
      (sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left hne)))
  have hg1 : g 1 = 0 := by linarith only [h0, hg0]
  fin_cases i
  · exact hg0
  · exact hg1

private theorem affine_relation_of_dependent_lifts {a b c : ℝ × ℝ} (hab : a ≠ b)
    (h : ¬ LinearIndependent ℝ (lift ∘ ![a, b, c])) :
    ∃ t : ℝ, c = affineLine a b t ∧ lift c = (1 - t) • lift a + t • lift b := by
  obtain ⟨g, hsum, i, hi⟩ := Fintype.not_linearIndependent_iff.mp h
  have hrel (j : Fin 4) : g 0 * lift a j + g 1 * lift b j + g 2 * lift c j = 0 := by
    simpa [Fin.sum_univ_succ, smul_eq_mul, add_assoc] using congrFun hsum j
  have h0 : g 0 + g 1 + g 2 = 0 := by simpa [lift] using hrel 0
  have hg2 : g 2 ≠ 0 := by
    intro h2
    have h1rel : g 0 * a.1 + g 1 * b.1 + g 2 * c.1 = 0 := hrel 1
    have h2rel : g 0 * a.2 + g 1 * b.2 + g 2 * c.2 = 0 := hrel 2
    have h10 : g 0 * (a.1 - b.1) = 0 := by
      linear_combination h1rel - b.1 * h0 - (c.1 - b.1) * h2
    have h20 : g 0 * (a.2 - b.2) = 0 := by
      linear_combination h2rel - b.2 * h0 - (c.2 - b.2) * h2
    have hg0 : g 0 = 0 := by
      by_contra hne
      exact hab (Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp h10).resolve_left hne))
        (sub_eq_zero.mp ((mul_eq_zero.mp h20).resolve_left hne)))
    have hg1 : g 1 = 0 := by linarith only [h0, hg0, h2]
    fin_cases i
    · exact hi hg0
    · exact hi hg1
    · exact hi h2
  let t := -g 1 / g 2
  have ht : g 2 * t = -g 1 := by
    dsimp only [t]
    rw [mul_comm, div_mul_cancel₀ _ hg2]
  have hcoord (j : Fin 4) : lift c j = (1 - t) * lift a j + t * lift b j := by
    apply mul_left_cancel₀ hg2
    linear_combination hrel j - lift a j * h0 + (lift a j - lift b j) * ht
  exact ⟨t, Prod.ext (hcoord 1) (hcoord 2), funext hcoord⟩

/-- Three distinct lifts are linearly independent, or their affine line is
a ruling of the quadric. This statement holds over the entire real chart. -/
theorem three_lifts_independent_or_ruling {a b c : ℝ × ℝ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    LinearIndependent ℝ (lift ∘ ![a, b, c]) ∨
      ∃ t : ℝ, c = affineLine a b t ∧ SameRuling a b := by
  by_cases h : LinearIndependent ℝ (lift ∘ ![a, b, c])
  · exact Or.inl h
  · obtain ⟨t, hc, hlift⟩ := affine_relation_of_dependent_lifts hab h
    have ht0 : t ≠ 0 := by
      intro ht
      exact hac (by simpa [affineLine, ht] using hc.symm)
    have ht1 : t ≠ 1 := by
      intro ht
      exact hbc (by simpa [affineLine, ht] using hc.symm)
    have hfour := congrFun hlift 3
    rw [hc] at hfour
    have hseg :
        (affineLine a b t).1 * (affineLine a b t).2 =
          (1 - t) * (a.1 * a.2) + t * (b.1 * b.2) := hfour
    have hprod : (t * (t - 1)) * ((b.1 - a.1) * (b.2 - a.2)) = 0 := by
      linear_combination hseg - affineLine_remainder a b t
    have hr := (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero ht0 (sub_ne_zero.mpr ht1))
    exact Or.inr ⟨t, hc, (mul_eq_zero.mp hr).imp
      (fun he => (sub_eq_zero.mp he).symm) (fun he => (sub_eq_zero.mp he).symm)⟩

def InFiber {m : Type*} (M : Matrix m (Fin 4) ℝ) (a : ℝ × ℝ) : Prop :=
  M *ᵥ lift a = 0

theorem affineLine_inFiber {m : Type*} {M : Matrix m (Fin 4) ℝ} {a b : ℝ × ℝ}
    (ha : InFiber M a) (hb : InFiber M b) (hr : SameRuling a b) (t : ℝ) :
    InFiber M (affineLine a b t) := by
  unfold InFiber at ha hb ⊢
  rw [lift_affineLine hr, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    ha, hb, smul_zero, smul_zero, add_zero]

private theorem rank_add_card_le_of_independent_kernel {m ι : Type*} [Fintype ι]
    {M : Matrix m (Fin 4) ℝ} {v : ι → Fin 4 → ℝ} (hv : ∀ i, M *ᵥ v i = 0)
    (hli : LinearIndependent ℝ v) : M.rank + Fintype.card ι ≤ 4 := by
  have hker (i : ι) : v i ∈ LinearMap.ker M.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.coe_mulVecLin]
    exact hv i
  let ks (i : ι) : LinearMap.ker M.mulVecLin := ⟨v i, hker i⟩
  have hliK : LinearIndependent ℝ ks :=
    LinearIndependent.of_comp (LinearMap.ker M.mulVecLin).subtype hli
  have hk := hliK.fintype_card_le_finrank
  have hdim := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  change M.rank + Module.finrank ℝ (LinearMap.ker M.mulVecLin) =
    Module.finrank ℝ (Fin 4 → ℝ) at hdim
  rw [Module.finrank_pi, Fintype.card_fin] at hdim
  omega

/-- Two distinct chart points in the fiber force matrix rank at most two. -/
theorem rank_le_two_of_two_fiber_points {m : Type*} {M : Matrix m (Fin 4) ℝ}
    {a b : ℝ × ℝ} (hab : a ≠ b) (ha : InFiber M a) (hb : InFiber M b) :
    M.rank ≤ 2 := by
  have hker (i : Fin 2) : M *ᵥ (lift ∘ ![a, b]) i = 0 := by
    fin_cases i
    · exact ha
    · exact hb
  have hr := rank_add_card_le_of_independent_kernel hker (two_lifts_independent hab)
  rw [Fintype.card_fin] at hr
  omega

/-- Rank-nullity makes the independent-lift branch a rank-at-most-one fiber. -/
theorem rank_le_one_of_independent_lifts {m : Type*} {M : Matrix m (Fin 4) ℝ}
    {a b c : ℝ × ℝ} (ha : InFiber M a) (hb : InFiber M b) (hc : InFiber M c)
    (hli : LinearIndependent ℝ (lift ∘ ![a, b, c])) : M.rank ≤ 1 := by
  have hker (i : Fin 3) : M *ᵥ (lift ∘ ![a, b, c]) i = 0 := by
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  have hr := rank_add_card_le_of_independent_kernel hker hli
  rw [Fintype.card_fin] at hr
  omega

/-- Three distinct fiber points force rank at most one or a whole affine
line of solutions in the Segre chart. -/
theorem three_fiber_points_rank_le_one_or_ruling {m : Type*} {M : Matrix m (Fin 4) ℝ}
    {a b c : ℝ × ℝ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : InFiber M a) (hb : InFiber M b) (hc : InFiber M c) :
    M.rank ≤ 1 ∨ ∃ t : ℝ, c = affineLine a b t ∧
      SameRuling a b ∧ ∀ s : ℝ, InFiber M (affineLine a b s) := by
  rcases three_lifts_independent_or_ruling hab hac hbc with hli | ⟨t, ht, hr⟩
  · exact Or.inl (rank_le_one_of_independent_lifts ha hb hc hli)
  · exact Or.inr ⟨t, ht, hr, affineLine_inFiber ha hb hr⟩

/-- The derivative columns in the two in-fiber variables. -/
def partialU {m : Type*} (M : Matrix m (Fin 4) ℝ) (v : ℝ) : m → ℝ :=
  M *ᵥ ![0, 1, 0, v]

def partialV {m : Type*} (M : Matrix m (Fin 4) ℝ) (u : ℝ) : m → ℝ :=
  M *ᵥ ![0, 0, 1, u]

private theorem direction_eq_zero {m : Type*} {M : Matrix m (Fin 4) ℝ} {a b : ℝ × ℝ}
    (ha : InFiber M a) (hb : InFiber M b) {k : ℝ} (hk : k ≠ 0) {d : Fin 4 → ℝ}
    (hd : lift b - lift a = k • d) : M *ᵥ d = 0 := by
  unfold InFiber at ha hb
  have h : k • (M *ᵥ d) = 0 := by
    rw [← Matrix.mulVec_smul, ← hd, Matrix.mulVec_sub, ha, hb, sub_zero]
  funext i
  have hi := congrFun h i
  change k * (M *ᵥ d) i = 0 at hi
  exact (mul_eq_zero.mp hi).resolve_left hk

/-- Distinct points on a ruling give a vanishing in-fiber derivative column
at every point of the ruling. -/
theorem partials_zero_on_ruling {m : Type*} {M : Matrix m (Fin 4) ℝ} {a b : ℝ × ℝ}
    (hab : a ≠ b) (ha : InFiber M a) (hb : InFiber M b) (hr : SameRuling a b) :
    (∀ t, partialU M (affineLine a b t).2 = 0) ∨
      (∀ t, partialV M (affineLine a b t).1 = 0) := by
  rcases hr with hx | hy
  · have hk : b.2 - a.2 ≠ 0 := sub_ne_zero.mpr (fun h => hab (Prod.ext hx h.symm))
    have hdiff : lift b - lift a = (b.2 - a.2) • ![0, 0, 1, a.1] := by
      funext i
      fin_cases i <;> norm_num [lift, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← hx]
      ring
    have hv : partialV M a.1 = 0 := direction_eq_zero ha hb hk hdiff
    right
    intro t
    have hcoord : (affineLine a b t).1 = a.1 := by
      simp only [affineLine, ← hx]
      ring
    rw [hcoord, hv]
  · have hk : b.1 - a.1 ≠ 0 := sub_ne_zero.mpr (fun h => hab (Prod.ext h.symm hy))
    have hdiff : lift b - lift a = (b.1 - a.1) • ![0, 1, 0, a.2] := by
      funext i
      fin_cases i <;> norm_num [lift, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← hy]
      ring
    have hu : partialU M a.2 = 0 := direction_eq_zero ha hb hk hdiff
    left
    intro t
    have hcoord : (affineLine a b t).2 = a.2 := by
      simp only [affineLine, ← hy]
      ring
    rw [hcoord, hu]

theorem partials_dependent_on_ruling {m : Type*} {M : Matrix m (Fin 4) ℝ} {a b : ℝ × ℝ}
    (hab : a ≠ b) (ha : InFiber M a) (hb : InFiber M b) (hr : SameRuling a b) (t : ℝ) :
    ¬ LinearIndependent ℝ
      ![partialU M (affineLine a b t).2, partialV M (affineLine a b t).1] := by
  intro hli
  rcases partials_zero_on_ruling hab ha hb hr with hu | hv
  · exact LinearIndependent.ne_zero (0 : Fin 2) hli (hu t)
  · exact LinearIndependent.ne_zero (1 : Fin 2) hli (hv t)

/-- The remaining rank-at-most-one case is degenerate because both in-fiber
columns are in the range of M, a space of dimension at most one. -/
theorem partials_dependent_of_rank_le_one {m : Type*} {M : Matrix m (Fin 4) ℝ}
    (hr : M.rank ≤ 1) (a : ℝ × ℝ) :
    ¬ LinearIndependent ℝ ![partialU M a.2, partialV M a.1] := by
  intro hli
  let d : Fin 2 → Fin 4 → ℝ := ![![0, 1, 0, a.2], ![0, 0, 1, a.1]]
  let ws (i : Fin 2) : LinearMap.range M.mulVecLin := ⟨M.mulVecLin (d i), ⟨d i, rfl⟩⟩
  have hcomp : (LinearMap.range M.mulVecLin).subtype ∘ ws =
      ![partialU M a.2, partialV M a.1] := by
    funext i
    fin_cases i <;> rfl
  have hliR : LinearIndependent ℝ ws :=
    LinearIndependent.of_comp (LinearMap.range M.mulVecLin).subtype (hcomp.symm ▸ hli)
  have htwo : 2 ≤ M.rank := by
    simpa only [Matrix.rank, Fintype.card_fin] using hliR.fintype_card_le_finrank
  omega

/-- A point with independent in-fiber derivative columns cannot share its
fiber with two other distinct points. -/
theorem partials_dependent_of_three_fiber_points {m : Type*} {M : Matrix m (Fin 4) ℝ}
    {a b c : ℝ × ℝ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : InFiber M a) (hb : InFiber M b) (hc : InFiber M c) :
    ¬ LinearIndependent ℝ ![partialU M a.2, partialV M a.1] := by
  rcases three_fiber_points_rank_le_one_or_ruling hab hac hbc ha hb hc with hr | ⟨_, _, hr, _⟩
  · exact partials_dependent_of_rank_le_one hr a
  · simpa [affineLine] using partials_dependent_on_ruling hab ha hb hr 0

/-- Each signed maximal minor of a rank-at-most-two 3×4 matrix vanishes:
apply this determinant identity with any column deletion. -/
theorem minor_eq_zero_of_rank_le_two {M : Matrix (Fin 3) (Fin 4) ℝ}
    (hr : M.rank ≤ 2) (cols : Fin 3 → Fin 4) :
    (M.submatrix id cols).det = 0 := by
  by_contra hdet
  have heq := Matrix.rank_of_det_ne_zero hdet
  have hle := (Matrix.rank_submatrix_le M id cols).trans hr
  rw [heq, Fintype.card_fin] at hle
  omega

end ZeroOneCRNT.SegreFiber
