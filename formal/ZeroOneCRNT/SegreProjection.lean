module

public import ZeroOneCRNT.ExclusionCertificates
public import ZeroOneCRNT.Reduction
public import ZeroOneCRNT.SegreFiber
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.RingTheory.Polynomial.Vieta

set_option linter.style.header false

/-! The generic univariate Segre projection for quadratic zero-one fields. -/

@[expose] public section

namespace ZeroOneCRNT

open Polynomial
open scoped BigOperators Matrix

/-- At fixed coordinate (t), the free coordinates (u,v) are ordered by
species index. The columns multiply (1,u,v,uv), respectively. -/
noncomputable def projectedMatrix (p : Coeff21) (axis : Species) :
    Matrix Species (Fin 4) ℝ[X] := fun i =>
  let a := fun j => C (signed p i (rowReactant axis j))
  ![a 0 + a 4 * X, a 1 + a 5 * X, a 2 + a 6 * X, a 3]

def projectedLift (axis : Species) (s : State) : Fin 4 → ℝ :=
  ![![1, s.2.1, s.2.2, s.2.1 * s.2.2],
    ![1, s.1, s.2.2, s.1 * s.2.2],
    ![1, s.1, s.2.1, s.1 * s.2.1]] axis

def freeSpecies (axis : Species) : Fin 2 → Species :=
  ![![1, 2], ![0, 2], ![0, 1]] axis

theorem freeSpecies_injective (axis : Species) : Function.Injective (freeSpecies axis) := by
  revert axis
  decide

def projectedPair (axis : Species) (s : State) : ℝ × ℝ :=
  (coord s (freeSpecies axis 0), coord s (freeSpecies axis 1))

theorem state_eq_of_projectedPair_eq (axis : Species) {s v : State}
    (ht : coord s axis = coord v axis) (hpair : projectedPair axis s = projectedPair axis v) :
    s = v := by
  rcases s with ⟨x, y, z⟩
  rcases v with ⟨x', y', z'⟩
  fin_cases axis <;>
    simp [projectedPair, freeSpecies, coord] at ht hpair ⊢ <;> tauto

theorem segreLift_projectedPair (axis : Species) (s : State) :
    SegreFiber.lift (projectedPair axis s) = projectedLift axis s := by
  fin_cases axis <;> rfl

/-- The projected coefficient matrix reconstructs all three equations of the
original quadratic field, including at a projected rank drop. -/
theorem projectedMatrix_mulVec (p : Coeff21) (axis : Species) (s : State) :
    (projectedMatrix p axis).map (Polynomial.eval (coord s axis)) *ᵥ projectedLift axis s =
      coord (f21 p s) := by
  rcases s with ⟨x, y, z⟩
  funext i
  simp only [f21, coord_fromCoords]
  fin_cases axis <;>
    norm_num [projectedMatrix, projectedLift, rowReactant, coord, monomial,
      Matrix.map_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

theorem eval_segreSignedMinors (M : Matrix Species (Fin 4) ℝ[X]) (t : ℝ) (i : Fin 4) :
    (segreSignedMinors M i).eval t = segreSignedMinors (M.map (Polynomial.eval t)) i := by
  fin_cases i <;>
    simp [segreSignedMinors, Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.map_apply]

/-- Evaluation commutes with the univariate signed-minor eliminant. -/
theorem eval_segreEliminant (M : Matrix Species (Fin 4) ℝ[X]) (t : ℝ) :
    (segreEliminant M).eval t = segreEliminant (M.map (Polynomial.eval t)) := by
  simp [segreEliminant, eval_segreSignedMinors]

/-- When all the maximal minors vanish at a projected coordinate, their
products in the eliminant share a squared linear factor. -/
theorem sq_dvd_segreEliminant_of_minors_zero (M : Matrix Species (Fin 4) ℝ[X]) (t : ℝ)
    (h : ∀ i, segreSignedMinors (M.map (Polynomial.eval t)) i = 0) :
    (X - C t) ^ 2 ∣ segreEliminant M := by
  have hd (i : Fin 4) : X - C t ∣ segreSignedMinors M i :=
    dvd_iff_isRoot.mpr ((eval_segreSignedMinors M t i).trans (h i))
  simpa only [segreEliminant, pow_two] using
    dvd_sub (mul_dvd_mul (hd 0) (hd 3)) (mul_dvd_mul (hd 1) (hd 2))

private theorem natDegree_det_le_column_sum (A : Matrix Species Species ℝ[X])
    (d : Species → ℕ) (h : ∀ i j, (A i j).natDegree ≤ d j) :
    A.det.natDegree ≤ d 0 + d 1 + d 2 := by
  let n := d 0 + d 1 + d 2
  have triple (a b c : Species) (hslots : d a + d b + d c ≤ n) :
      (A 0 a * A 1 b * A 2 c).natDegree ≤ n :=
    (natDegree_mul_le_of_le (natDegree_mul_le_of_le (h 0 a) (h 1 b)) (h 2 c)).trans hslots
  have sub {p q : ℝ[X]} (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n) :
      (p - q).natDegree ≤ n :=
    (natDegree_sub_le_of_le hp hq).trans_eq (max_self n)
  have add {p q : ℝ[X]} (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n) :
      (p + q).natDegree ≤ n := natDegree_add_le_of_degree_le hp hq
  rw [Matrix.det_fin_three]
  exact sub (add (add (sub (sub
    (triple 0 1 2 le_rfl)
    (triple 0 2 1 (by dsimp [n]; omega)))
    (triple 1 0 2 (by dsimp [n]; omega)))
    (triple 1 2 0 (by dsimp [n]; omega)))
    (triple 2 0 1 (by dsimp [n]; omega)))
    (triple 2 1 0 (by dsimp [n]; omega))

/-- An affine matrix with constant last column has a signed-minor eliminant
of degree at most five, regardless of cancellations or specialized rank. -/
theorem segreEliminant_natDegree_le (M : Matrix Species (Fin 4) ℝ[X])
    (haffine : ∀ i j, (M i j).natDegree ≤ 1) (hconstant : ∀ i, (M i 3).natDegree = 0) :
    (segreEliminant M).natDegree ≤ 5 := by
  have pairMinor (j k : Fin 4) : (M.submatrix id ![j, k, 3]).det.natDegree ≤ 2 := by
    apply natDegree_det_le_column_sum _ (![1, 1, 0] : Species → ℕ)
    intro i l
    fin_cases l
    · exact haffine i j
    · exact haffine i k
    · exact (hconstant i).le
  have lastMinor : (M.submatrix id ![0, 1, 2]).det.natDegree ≤ 3 :=
    natDegree_det_le_column_sum _ (fun _ => 1) (fun i j => haffine i (![0, 1, 2] j))
  have h₀ : (segreSignedMinors M 0).natDegree ≤ 2 := pairMinor 1 2
  have h₁ : (segreSignedMinors M 1).natDegree ≤ 2 := by
    change (-(M.submatrix id ![0, 2, 3]).det).natDegree ≤ 2
    rw [natDegree_neg]
    exact pairMinor 0 2
  have h₂ : (segreSignedMinors M 2).natDegree ≤ 2 := pairMinor 0 1
  have h₃ : (segreSignedMinors M 3).natDegree ≤ 3 := by
    change (-(M.submatrix id ![0, 1, 2]).det).natDegree ≤ 3
    rw [natDegree_neg]
    exact lastMinor
  exact (natDegree_sub_le_of_le (natDegree_mul_le_of_le h₀ h₃)
    (natDegree_mul_le_of_le h₁ h₂)).trans (by decide)

noncomputable def projectedEliminant (p : Coeff21) (axis : Species) : ℝ[X] :=
  segreEliminant (projectedMatrix p axis)

theorem projectedEliminant_natDegree_le (p : Coeff21) (axis : Species) :
    (projectedEliminant p axis).natDegree ≤ 5 := by
  have haffine (a b : ℝ) : (C a + C b * X).natDegree ≤ 1 := by
    apply natDegree_add_le_of_degree_le
    · simp
    · simpa only [pow_one] using natDegree_C_mul_X_pow_le b 1
  apply segreEliminant_natDegree_le
  · intro i j
    fin_cases j
    · exact haffine _ _
    · exact haffine _ _
    · exact haffine _ _
    · change (C (signed p i (rowReactant axis 3))).natDegree ≤ 1
      simp
  · intro i
    exact natDegree_C _

theorem projectedEliminant_zero_of_steady_state (p : Coeff21) (axis : Species) {s : State}
    (hf : f21 p s = (0, 0, 0)) : (projectedEliminant p axis).eval (coord s axis) = 0 := by
  have h := projectedMatrix_mulVec p axis s
  rw [hf] at h
  have zero_coords : coord (0, 0, 0) = 0 := by
    funext i
    fin_cases i <;> rfl
  rw [zero_coords] at h
  rw [projectedEliminant, eval_segreEliminant]
  fin_cases axis
  · exact segreEliminant_eq_zero_of_mulVec _ s.2.1 s.2.2 h
  · exact segreEliminant_eq_zero_of_mulVec _ s.1 s.2.2 h
  · exact segreEliminant_eq_zero_of_mulVec _ s.1 s.2.1 h

/-- Every physical equilibrium projects to a root of a polynomial of degree at
most five. The formula is univariate after fixing the rates and the axis. -/
theorem physical_projectedEliminant_zero_of_steady_state (κ : StdReaction → ℝ)
    (hκ : ∀ e, 0 ≤ κ e) (axis : Species) {s : State} (hf : f κ s = (0, 0, 0)) :
    (projectedEliminant (coeffOfRates κ hκ) axis).eval (coord s axis) = 0 :=
  projectedEliminant_zero_of_steady_state _ axis ((coeffOfRates_agrees κ hκ).1 ▸ hf)

/-- The in-fiber partial derivatives are the two columns of the original
Jacobian indexed by the free species. -/
theorem projectedPartials_eq_J21_columns (p : Coeff21) (axis : Species) (s : State) :
    let M := (projectedMatrix p axis).map (Polynomial.eval (coord s axis))
    let uv := projectedPair axis s
    ![SegreFiber.partialU M uv.2, SegreFiber.partialV M uv.1] =
      (J21 p s).col ∘ freeSpecies axis := by
  rcases s with ⟨x, y, z⟩
  funext j i
  change _ = J21 p (x, y, z) i (freeSpecies axis j)
  fin_cases axis <;> fin_cases j <;>
    norm_num [projectedMatrix, projectedPair, freeSpecies, J21, SegreFiber.partialU,
      SegreFiber.partialV, rowReactant, coord, dMonomial,
      Matrix.map_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

theorem projectedPair_inFiber (p : Coeff21) (axis : Species) {s : State}
    (hf : f21 p s = (0, 0, 0)) :
    SegreFiber.InFiber ((projectedMatrix p axis).map (Polynomial.eval (coord s axis)))
      (projectedPair axis s) := by
  rw [SegreFiber.InFiber, segreLift_projectedPair, projectedMatrix_mulVec, hf]
  funext i
  fin_cases i <;> rfl

theorem detJ21_eq_zero_of_three_in_projected_fiber (p : Coeff21) (axis : Species)
    {a b c : State} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (htb : coord a axis = coord b axis) (htc : coord a axis = coord c axis)
    (ha : f21 p a = (0, 0, 0)) (hb : f21 p b = (0, 0, 0)) (hc : f21 p c = (0, 0, 0)) :
    detJ21 p a = 0 := by
  let M := (projectedMatrix p axis).map (Polynomial.eval (coord a axis))
  have hfa : SegreFiber.InFiber M (projectedPair axis a) := projectedPair_inFiber p axis ha
  have hfb : SegreFiber.InFiber M (projectedPair axis b) := by
    dsimp [M]
    rw [htb]
    exact projectedPair_inFiber p axis hb
  have hfc : SegreFiber.InFiber M (projectedPair axis c) := by
    dsimp [M]
    rw [htc]
    exact projectedPair_inFiber p axis hc
  have hdep := SegreFiber.partials_dependent_of_three_fiber_points
    (fun h => hab (state_eq_of_projectedPair_eq axis htb h))
    (fun h => hac (state_eq_of_projectedPair_eq axis htc h))
    (fun h => hbc (state_eq_of_projectedPair_eq axis (htb.symm.trans htc) h)) hfa hfb hfc
  by_contra hdet
  apply hdep
  rw [projectedPartials_eq_J21_columns p axis a]
  exact (Matrix.linearIndependent_cols_of_det_ne_zero hdet).comp (freeSpecies axis)
    (freeSpecies_injective axis)

theorem sq_dvd_projectedEliminant_of_two_in_fiber (p : Coeff21) (axis : Species)
    {a b : State} (hab : a ≠ b) (ht : coord a axis = coord b axis)
    (ha : f21 p a = (0, 0, 0)) (hb : f21 p b = (0, 0, 0)) :
    (X - C (coord a axis)) ^ 2 ∣ projectedEliminant p axis := by
  let M := (projectedMatrix p axis).map (Polynomial.eval (coord a axis))
  have hfa : SegreFiber.InFiber M (projectedPair axis a) := projectedPair_inFiber p axis ha
  have hfb : SegreFiber.InFiber M (projectedPair axis b) := by
    dsimp [M]
    rw [ht]
    exact projectedPair_inFiber p axis hb
  have hr := SegreFiber.rank_le_two_of_two_fiber_points
    (fun hp => hab (state_eq_of_projectedPair_eq axis ht hp)) hfa hfb
  apply sq_dvd_segreEliminant_of_minors_zero
  intro i
  fin_cases i
  · exact SegreFiber.minor_eq_zero_of_rank_le_two hr ![1, 2, 3]
  · exact neg_eq_zero.mpr (SegreFiber.minor_eq_zero_of_rank_le_two hr ![0, 2, 3])
  · exact SegreFiber.minor_eq_zero_of_rank_le_two hr ![0, 1, 3]
  · exact neg_eq_zero.mpr (SegreFiber.minor_eq_zero_of_rank_le_two hr ![0, 1, 2])

/-- The roots of a nonzero projected eliminant contain the projections of
distinct nondegenerate equilibria with multiplicity. -/
theorem projectedEliminant_roots_contains (p : Coeff21) (axis : Species)
    (hE : projectedEliminant p axis ≠ 0) {n : ℕ} (s : Fin n → State)
    (hinj : Function.Injective s)
    (hs : ∀ i, f21 p (s i) = (0, 0, 0) ∧ detJ21 p (s i) ≠ 0) :
    ((Finset.univ : Finset (Fin n)).val.map (fun i => coord (s i) axis)) ≤
      (projectedEliminant p axis).roots := by
  classical
  apply Multiset.le_iff_count.mpr
  intro t
  rw [Multiset.count_map, Polynomial.count_roots]
  let fiber := (Finset.univ : Finset (Fin n)).filter fun i => t = coord (s i) axis
  change fiber.card ≤ (projectedEliminant p axis).rootMultiplicity t
  have coord_eq (i : Fin n) (hi : i ∈ fiber) : t = coord (s i) axis :=
    (Finset.mem_filter.mp hi).2
  by_cases hnonempty : fiber.Nonempty
  · obtain ⟨i, hi⟩ := hnonempty
    by_cases htwo : ∃ j ∈ fiber, i ≠ j
    · obtain ⟨j, hj, hij⟩ := htwo
      have hsubset : fiber ⊆ {i, j} := by
        intro k hk
        by_contra hnot
        have hki : k ≠ i := fun h => hnot (Finset.mem_insert.mpr (Or.inl h))
        have hkj : k ≠ j := fun h =>
          hnot (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr h))
        exact (hs i).2 (detJ21_eq_zero_of_three_in_projected_fiber p axis
          (fun eq => hij (hinj eq)) (fun eq => hki (hinj eq).symm)
          (fun eq => hkj (hinj eq).symm) ((coord_eq i hi).symm.trans (coord_eq j hj))
          ((coord_eq i hi).symm.trans (coord_eq k hk)) (hs i).1 (hs j).1 (hs k).1)
      have hcard : fiber.card ≤ 2 := by
        simpa [hij] using Finset.card_le_card hsubset
      apply hcard.trans
      apply (le_rootMultiplicity_iff hE).mpr
      rw [coord_eq i hi]
      exact sq_dvd_projectedEliminant_of_two_in_fiber p axis (fun eq => hij (hinj eq))
        ((coord_eq i hi).symm.trans (coord_eq j hj)) (hs i).1 (hs j).1
    · have hsubset : fiber ⊆ {i} := by
        intro j hj
        exact Finset.mem_singleton.mpr (not_ne_iff.mp (fun hij => htwo ⟨j, hj, hij⟩)).symm
      have hcard : fiber.card ≤ 1 := by simpa using Finset.card_le_card hsubset
      apply hcard.trans
      apply (le_rootMultiplicity_iff hE).mpr
      rw [pow_one, dvd_iff_isRoot, coord_eq i hi]
      exact projectedEliminant_zero_of_steady_state p axis (hs i).1
  · rw [Finset.not_nonempty_iff_eq_empty.mp hnonempty, Finset.card_empty]
    exact Nat.zero_le _

/-- With five distinct nondegenerate equilibria and a nonzero projection,
the projection polynomial has degree five and all its roots are accounted
for, even when two equilibria share a coordinate. -/
theorem projectedEliminant_roots_eq_of_five (p : Coeff21) (axis : Species)
    (hE : projectedEliminant p axis ≠ 0) (s : Fin 5 → State) (hinj : Function.Injective s)
    (hs : ∀ i, f21 p (s i) = (0, 0, 0) ∧ detJ21 p (s i) ≠ 0) :
    (projectedEliminant p axis).natDegree = 5 ∧
      (projectedEliminant p axis).roots =
        ((Finset.univ : Finset (Fin 5)).val.map (fun i => coord (s i) axis)) := by
  have hle := projectedEliminant_roots_contains p axis hE s hinj hs
  have hlower : 5 ≤ (projectedEliminant p axis).roots.card := by
    simpa using Multiset.card_le_card hle
  have hupper : (projectedEliminant p axis).roots.card ≤ 5 :=
    (card_roots' _).trans (projectedEliminant_natDegree_le p axis)
  refine ⟨le_antisymm (projectedEliminant_natDegree_le p axis) (hlower.trans (card_roots' _)), ?_⟩
  exact (Multiset.eq_of_le_of_card_le hle (by simpa using hupper)).symm

/-- A single nonzero specialized projection bounds the number of distinct
nondegenerate positive equilibria of the physical network by five. -/
theorem physical_pos_ss_count_le_five_of_nonzero_projection (κ : StdReaction → ℝ)
    (hκ : ∀ e, 0 ≤ κ e) (axis : Species) (hE : projectedEliminant (coeffOfRates κ hκ) axis ≠ 0)
    {n : ℕ} (s : Fin n → State) (hinj : Function.Injective s)
    (hs : ∀ i, IsNondegeneratePosSS κ (s i)) : n ≤ 5 := by
  let p := coeffOfRates κ hκ
  have hss (i : Fin n) : f21 p (s i) = (0, 0, 0) ∧ detJ21 p (s i) ≠ 0 := by
    obtain ⟨_, hf, hd⟩ := hs i
    refine ⟨?_, ?_⟩
    · rwa [(coeffOfRates_agrees κ hκ).1]
    · change (J21 p (s i)).det ≠ 0
      rwa [(coeffOfRates_agrees κ hκ).2]
  have hcount : n ≤ (projectedEliminant p axis).roots.card := by
    simpa using Multiset.card_le_card (projectedEliminant_roots_contains p axis hE s hinj hss)
  exact hcount.trans ((card_roots' _).trans (projectedEliminant_natDegree_le p axis))

/-- Dividing by the leading coefficient and removing the alternating sign
gives the elementary symmetric function of the corresponding degree. -/
theorem monicQuinticAlternatingCoefficient_eq_esymm (E : ℝ[X]) (hE : E ≠ 0)
    (hdegree : E.natDegree = 5) (hcard : E.roots.card = E.natDegree) (j : ℕ) (hj : j ≤ 5) :
    (-1 : ℝ) ^ (5 - j) * (E.coeff j / E.leadingCoeff) = E.roots.esymm (5 - j) := by
  have hl : E.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hE
  have hc := coeff_eq_esymm_roots_of_card hcard (k := j) (hdegree.symm ▸ hj)
  rw [hdegree] at hc
  have hsign : (-1 : ℝ) ^ (5 - j) * (-1 : ℝ) ^ (5 - j) = 1 := by
    rw [← mul_pow]
    norm_num
  have hnormalize : E.leadingCoeff * (-1 : ℝ) ^ (5 - j) *
      E.roots.esymm (5 - j) / E.leadingCoeff =
      (-1 : ℝ) ^ (5 - j) * E.roots.esymm (5 - j) := by
    rw [mul_assoc, mul_div_cancel_left₀ _ hl]
  rw [hc, hnormalize, ← mul_assoc, hsign, one_mul]

/-- With five nondegenerate positive equilibria, every coefficient of the
monic projected quintic has the alternating sign used in the archive. -/
theorem projectedEliminant_alternating_signs_of_five (p : Coeff21) (axis : Species)
    (hE : projectedEliminant p axis ≠ 0) (s : Fin 5 → State) (hinj : Function.Injective s)
    (hs : ∀ i, Positive (s i) ∧ f21 p (s i) = (0, 0, 0) ∧ detJ21 p (s i) ≠ 0)
    (j : ℕ) (hj : j ≤ 5) :
    let E := projectedEliminant p axis
    0 < (-1 : ℝ) ^ (5 - j) * (E.coeff j / E.leadingCoeff) := by
  let E := projectedEliminant p axis
  change 0 < (-1 : ℝ) ^ (5 - j) * (E.coeff j / E.leadingCoeff)
  obtain ⟨hdegree, hroots⟩ :=
    projectedEliminant_roots_eq_of_five p axis hE s hinj (fun i => (hs i).2)
  change E.natDegree = 5 at hdegree
  change E.roots = _ at hroots
  have hcard : E.roots.card = E.natDegree := by rw [hroots, hdegree]; simp
  have he : 0 < E.roots.esymm (5 - j) := by
    rw [hroots, Finset.esymm_map_val]
    exact Finset.sum_pos
      (fun t _ => Finset.prod_pos (fun i _ => (positive_iff_coord _).mp (hs i).1 axis))
      (Finset.powersetCard_nonempty.mpr (by simp))
  rw [monicQuinticAlternatingCoefficient_eq_esymm E hE hdegree hcard j hj]
  exact he

/-- The coefficient signs apply to original physical rates and the original
Jacobian whenever the specialized projection is nonzero. -/
theorem physical_projectedEliminant_alternating_signs_of_five (κ : StdReaction → ℝ)
    (hκ : ∀ e, 0 ≤ κ e) (axis : Species)
    (hE : projectedEliminant (coeffOfRates κ hκ) axis ≠ 0)
    (s : Fin 5 → State) (hinj : Function.Injective s) (hs : ∀ i, IsNondegeneratePosSS κ (s i))
    (j : ℕ) (hj : j ≤ 5) :
    let E := projectedEliminant (coeffOfRates κ hκ) axis
    0 < (-1 : ℝ) ^ (5 - j) * (E.coeff j / E.leadingCoeff) := by
  apply projectedEliminant_alternating_signs_of_five _ axis hE s hinj _ j hj
  intro i
  obtain ⟨hpos, hf, hd⟩ := hs i
  refine ⟨hpos, ?_, ?_⟩
  · rwa [(coeffOfRates_agrees κ hκ).1]
  · change (J21 (coeffOfRates κ hκ) (s i)).det ≠ 0
    rwa [(coeffOfRates_agrees κ hκ).2]

/-- With no empty-source reaction, division by the projected coordinate gives
a polynomial of degree at most four, with every positive equilibrium still
projecting to a root. -/
theorem physical_projectedEliminant_quartic_of_no_empty_source (κ : StdReaction → ℝ)
    (hκ : ∀ e, 0 ≤ κ e) (hempty : ∀ e : StdReaction, e.val.1 = 0 → κ e = 0)
    (axis : Species) :
    ∃ Q : ℝ[X], projectedEliminant (coeffOfRates κ hκ) axis = X * Q ∧
      Q.natDegree ≤ 4 ∧ ∀ s : State, Positive s → f κ s = (0, 0, 0) →
        Q.eval (coord s axis) = 0 := by
  let p := coeffOfRates κ hκ
  let M := (projectedMatrix p axis).map (Polynomial.eval 0)
  have hzero (i : Species) : signed p i 0 = 0 := by
    rw [signed_coeffOfRates]
    apply Finset.sum_eq_zero
    intro e _
    split
    · rename_i he
      rw [hempty e he, zero_mul]
    · rfl
  have hsource : rowReactant axis 0 = 0 := by
    fin_cases axis <;> rfl
  have hcol (i : Species) : M i 0 = 0 := by
    simp [M, projectedMatrix, hsource, hzero i, Matrix.map_apply]
  have hm : M *ᵥ ![1, 0, 0, (0 : ℝ) * 0] = 0 := by
    funext i
    norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hcol i]
  have hd : X ∣ projectedEliminant p axis := by
    apply X_dvd_iff.mpr
    rw [coeff_zero_eq_eval_zero, projectedEliminant, eval_segreEliminant]
    exact segreEliminant_eq_zero_of_mulVec M 0 0 hm
  obtain ⟨Q, hQ⟩ := hd
  refine ⟨Q, hQ, ?_, ?_⟩
  · by_cases hq : Q = 0
    · simp [hq]
    · have hdegree := projectedEliminant_natDegree_le p axis
      rw [hQ, natDegree_mul X_ne_zero hq, natDegree_X] at hdegree
      omega
  · intro s hpos hf
    have h := physical_projectedEliminant_zero_of_steady_state κ hκ axis hf
    change (projectedEliminant p axis).eval (coord s axis) = 0 at h
    rw [hQ, eval_mul, eval_X] at h
    exact (mul_eq_zero.mp h).resolve_left ((positive_iff_coord s).mp hpos axis).ne'

/-- Without the empty source, the obligatory zero root of a nonzero projection
leaves room for at most four distinct nondegenerate positive equilibria. -/
theorem physical_pos_ss_count_le_four_of_no_empty_source (κ : StdReaction → ℝ)
    (hκ : ∀ e, 0 ≤ κ e) (hempty : ∀ e : StdReaction, e.val.1 = 0 → κ e = 0)
    (axis : Species) (hE : projectedEliminant (coeffOfRates κ hκ) axis ≠ 0)
    {n : ℕ} (s : Fin n → State) (hinj : Function.Injective s)
    (hs : ∀ i, IsNondegeneratePosSS κ (s i)) : n ≤ 4 := by
  classical
  let p := coeffOfRates κ hκ
  let E := projectedEliminant p axis
  let xs := (Finset.univ : Finset (Fin n)).val.map (fun i => coord (s i) axis)
  have hss (i : Fin n) : f21 p (s i) = (0, 0, 0) ∧ detJ21 p (s i) ≠ 0 := by
    obtain ⟨_, hf, hd⟩ := hs i
    refine ⟨?_, ?_⟩
    · rwa [(coeffOfRates_agrees κ hκ).1]
    · change (J21 p (s i)).det ≠ 0
      rwa [(coeffOfRates_agrees κ hκ).2]
  have hxs : xs ≤ E.roots := projectedEliminant_roots_contains p axis hE s hinj hss
  obtain ⟨Q, hQ, _, _⟩ := physical_projectedEliminant_quartic_of_no_empty_source κ hκ hempty axis
  change E = X * Q at hQ
  have hroot : 0 ∈ E.roots := by
    apply (mem_roots hE).mpr
    change E.IsRoot 0
    rw [IsRoot, hQ, eval_mul, eval_X, zero_mul]
  have hnzero : 0 ∉ xs := by
    intro hz
    obtain ⟨i, _, hi⟩ := Multiset.mem_map.mp hz
    exact ((positive_iff_coord _).mp (hs i).1 axis).ne' hi
  have hall : 0 ::ₘ xs ≤ E.roots := by
    apply Multiset.le_iff_count.mpr
    intro t
    by_cases ht : t = 0
    · subst t
      rw [Multiset.count_cons_self, Multiset.count_eq_zero_of_notMem hnzero, zero_add]
      exact Multiset.count_pos.mpr hroot
    · rw [Multiset.count_cons_of_ne ht]
      exact Multiset.le_iff_count.mp hxs t
  have hcount : n + 1 ≤ E.roots.card := by
    simpa [xs] using Multiset.card_le_card hall
  have hbound := hcount.trans ((card_roots' E).trans (projectedEliminant_natDegree_le p axis))
  omega

end ZeroOneCRNT
