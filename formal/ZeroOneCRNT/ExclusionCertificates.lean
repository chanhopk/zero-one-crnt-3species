module

public import ZeroOneCRNT.Basic
public import Mathlib.Algebra.Polynomial.BigOperators
public import ZeroOneCRNT.MonomialCertificates
public import ZeroOneCRNT.SourceRateNormalization
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Tactic.Positivity
public import Mathlib.Logic.Equiv.Basic

set_option linter.style.header false

/-!
# Seven-reaction exclusion certificate for orbit 7774721

The source order, minor signs and coefficient orientation follow
`EXCLUSION_GUIDE.md` (`proofs/EXCLUSION_GUIDE.md` in the Lab workspace) and
`raw_eliminants` in `search/algebraic/m7_s7_close46.py`.
-/

@[expose] public section

namespace ZeroOneCRNT

open scoped BigOperators Matrix
open Polynomial

/-- The seven reactions in increasing source-mask order: ∅ → ABC, A → ABC,
B → ABC, AB → C, C → ABC, AC → B, BC → A. -/
def orbit7774721Reaction : Fin 7 → StdReaction :=
  ![⟨(0, 7), by decide⟩, ⟨(1, 7), by decide⟩, ⟨(2, 7), by decide⟩, ⟨(4, 3), by decide⟩,
    ⟨(3, 7), by decide⟩, ⟨(5, 2), by decide⟩, ⟨(6, 1), by decide⟩]

noncomputable def orbit7774721Rates (p q r : ℝ) : StdReaction → ℝ :=
  liftRates orbit7774721Reaction (![1, 1, 1, p, 1, q, r] : Fin 7 → ℝ)

theorem orbit7774721_f (p q r x y z : ℝ) :
    f (orbit7774721Rates p q r) (x, y, z) =
      (1 + y + z - p * x * y - q * x * z + r * y * z,
       1 + x + z - p * x * y + q * x * z - r * y * z,
       1 + x + y + p * x * y - q * x * z - r * y * z) := by
  apply state_ext
  intro i
  simp only [f, coord_fromCoords, orbit7774721Rates, mul_assoc, sum_liftRates]
  fin_cases i <;>
    norm_num [Fin.sum_univ_succ, orbit7774721Reaction, net, stoich, present,
      reactantComplex, monomial, coord] <;> ring

/-- At fixed coordinate `t`, columns are the coefficients of `1, u, v, u*v`
where `u, v` are the remaining coordinates in axis order. -/
def orbit7774721Matrix (axis : Species) (p q r t : ℝ) : Matrix Species (Fin 4) ℝ :=
  ![!![1, 1 - p * t, 1 - q * t, r;
       1 + t, -(p * t), 1 + q * t, -r;
       1 + t, 1 + p * t, -(q * t), -r],
    !![1 + t, -(p * t), 1 + r * t, -q;
       1, 1 - p * t, 1 - r * t, q;
       1 + t, 1 + p * t, -(r * t), -q],
    !![1 + t, -(q * t), 1 + r * t, -p;
       1 + t, 1 + q * t, -(r * t), -p;
       1, 1 - q * t, 1 - r * t, p]] axis

def orbit7774721SegreLift (axis : Species) (s : State) : Fin 4 → ℝ :=
  ![![1, s.2.1, s.2.2, s.2.1 * s.2.2],
    ![1, s.1, s.2.2, s.1 * s.2.2],
    ![1, s.1, s.2.1, s.1 * s.2.1]] axis

theorem orbit7774721_matrix_mulVec (axis : Species) (p q r : ℝ) (s : State) :
    orbit7774721Matrix axis p q r (coord s axis) *ᵥ orbit7774721SegreLift axis s =
      coord (f (orbit7774721Rates p q r) s) := by
  rcases s with ⟨x, y, z⟩
  rw [orbit7774721_f]
  funext i
  fin_cases axis <;> fin_cases i <;>
    norm_num [orbit7774721Matrix, orbit7774721SegreLift, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ, coord] <;> ring

/-- Delete column `i` and multiply the resulting determinant by `(-1)^i`. -/
def segreSignedMinors {R : Type*} [CommRing R] (M : Matrix Species (Fin 4) R) : Fin 4 → R :=
  ![(M.submatrix id ![1, 2, 3]).det, -(M.submatrix id ![0, 2, 3]).det,
    (M.submatrix id ![0, 1, 3]).det, -(M.submatrix id ![0, 1, 2]).det]

def segreEliminant {R : Type*} [CommRing R] (M : Matrix Species (Fin 4) R) : R :=
  let d := segreSignedMinors M
  d 0 * d 3 - d 1 * d 2

/-- Here `a,b` are the rates on pairs containing the projected species,
and `c` is the rate on the opposite pair. Coefficients are in ascending degree. -/
def orbit7774721SymmetricCoeffs (a b c : ℝ) : Fin 6 → ℝ :=
  ![-c * (4 * c - 3),
    -2 * c * (4 * a * c - a + 4 * b * c - b + 2 * c - 3),
    -c * (16 * a * b * c + 16 * a * b + 8 * a * c - 7 * a + 8 * b * c - 7 * b + c),
    -2 * c * (4 * a ^ 2 * b - a ^ 2 + 4 * a * b ^ 2 + 8 * a * b * c +
      8 * a * b + a * c - b ^ 2 + b * c),
    4 * a * b * c * (4 * a * b - 3 * a - 3 * b - c),
    16 * a ^ 2 * b ^ 2 * c]

def orbit7774721Coeffs (axis : Species) (p q r : ℝ) : Fin 6 → ℝ :=
  ![orbit7774721SymmetricCoeffs p q r, orbit7774721SymmetricCoeffs p r q,
    orbit7774721SymmetricCoeffs q r p] axis

/-- The polynomial from the signed minors, with its leading term already oriented
positively on the positive parameter domain. -/
noncomputable def orbit7774721Eliminant (axis : Species) (p q r : ℝ) : ℝ[X] :=
  ∑ i : Fin 6, C (orbit7774721Coeffs axis p q r i) * X ^ i.val

theorem orbit7774721_eval_eliminant (axis : Species) (p q r t : ℝ) :
    (orbit7774721Eliminant axis p q r).eval t =
      segreEliminant (orbit7774721Matrix axis p q r t) := by
  rw [orbit7774721Eliminant, eval_finsetSum]
  fin_cases axis <;>
    norm_num [Fin.sum_univ_succ, orbit7774721Coeffs, orbit7774721SymmetricCoeffs, segreEliminant,
      segreSignedMinors, orbit7774721Matrix, Matrix.det_fin_three, Matrix.submatrix_apply] <;> ring

private theorem orbit7774721_eliminant_coeff (axis : Species) (p q r : ℝ) (i : Fin 6) :
    (orbit7774721Eliminant axis p q r).coeff i.val = orbit7774721Coeffs axis p q r i := by
  rw [orbit7774721Eliminant, finsetSum_coeff, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have hval : j.val ≠ i.val := fun h => hji (Fin.ext h)
    simp [Ne.symm hval]
  · simp

theorem orbit7774721_eliminant_coeff_five_pos (axis : Species) {p q r : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) : 0 < (orbit7774721Eliminant axis p q r).coeff 5 := by
  change 0 < (orbit7774721Eliminant axis p q r).coeff (5 : Fin 6).val
  rw [orbit7774721_eliminant_coeff]
  fin_cases axis
  · change 0 < 16 * p ^ 2 * q ^ 2 * r
    positivity
  · change 0 < 16 * p ^ 2 * r ^ 2 * q
    positivity
  · change 0 < 16 * q ^ 2 * r ^ 2 * p
    positivity

/-- For a quintic with positive leading coefficient, the signed degree-three test
is the degree-three coefficient itself. -/
noncomputable def orbit7774721Cubic (axis : Species) (p q r : ℝ) : ℝ :=
  (orbit7774721Eliminant axis p q r).coeff 3

theorem orbit7774721_cubic_sum (p q r : ℝ) :
    orbit7774721Cubic 0 p q r + orbit7774721Cubic 1 p q r + orbit7774721Cubic 2 p q r =
      -16 * p * q * r * (2 * p + 2 * q + 2 * r + 3) := by
  unfold orbit7774721Cubic
  change (orbit7774721Eliminant 0 p q r).coeff (3 : Fin 6).val +
    (orbit7774721Eliminant 1 p q r).coeff (3 : Fin 6).val +
    (orbit7774721Eliminant 2 p q r).coeff (3 : Fin 6).val = _
  simp only [orbit7774721_eliminant_coeff]
  norm_num [orbit7774721Coeffs, orbit7774721SymmetricCoeffs]
  ring

theorem orbit7774721_cubic_sum_neg {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) :
    orbit7774721Cubic 0 p q r + orbit7774721Cubic 1 p q r + orbit7774721Cubic 2 p q r < 0 := by
  rw [orbit7774721_cubic_sum]
  have h : 0 < 16 * p * q * r * (2 * p + 2 * q + 2 * r + 3) := by positivity
  linarith only [neg_neg_of_pos h]

theorem orbit7774721_cubic_certificate {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) :
    ¬ (∀ axis, 0 ≤ orbit7774721Cubic axis p q r) := by
  intro h
  linarith only [h 0, h 1, h 2, orbit7774721_cubic_sum_neg hp hq hr]

/-- The archived test is the oriented cubic coefficient divided by twice
the rate opposite the projected species. -/
theorem orbit7774721_cubic_eq_archived_test (axis : Species) (p q r : ℝ) :
    orbit7774721Cubic axis p q r =
      2 * (![r, q, p] : Species → ℝ) axis *
        MonomialCertificates.eval ![p, q, r]
          (MonomialCertificates.orbit7774721Test axis).polynomial := by
  rw [MonomialCertificates.orbit7774721_eval_test]
  unfold orbit7774721Cubic orbit7774721Eliminant
  rw [Polynomial.finsetSum_coeff]
  fin_cases axis <;>
    norm_num [Fin.sum_univ_succ, orbit7774721Coeffs, orbit7774721SymmetricCoeffs,
      MonomialCertificates.orbit7774721PrimitiveValue] <;> ring

theorem orbit7774721_checked_cubic_certificate {p q r : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) :
    ¬ ∀ axis, 0 < orbit7774721Cubic axis p q r := by
  intro h
  have hparams (i : Species) : 0 < (![p, q, r] : Species → ℝ) i := by
    fin_cases i
    · exact hp
    · exact hq
    · exact hr
  apply MonomialCertificates.orbit7774721_primitive_certificate hparams
  intro axis
  have hfactor : 0 < 2 * (![r, q, p] : Species → ℝ) axis := by
    apply mul_pos (by norm_num)
    fin_cases axis
    · exact hr
    · exact hq
    · exact hp
  have haxis := h axis
  rw [orbit7774721_cubic_eq_archived_test] at haxis
  exact (mul_pos_iff_of_pos_left hfactor).mp haxis

theorem segreEliminant_eq_zero_of_mulVec (M : Matrix Species (Fin 4) ℝ) (u v : ℝ)
    (h : M *ᵥ ![1, u, v, u * v] = 0) : segreEliminant M = 0 := by
  -- The lifted kernel vector has first entry 1, so solve for column 0.
  have hcol (i : Species) : M i 0 = -(M i 1 * u + M i 2 * v + M i 3 * (u * v)) := by
    have hi := congrFun h i
    norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at hi
    linarith only [hi]
  norm_num [segreEliminant, segreSignedMinors, Matrix.det_fin_three, Matrix.submatrix_apply]
  rw [hcol 0, hcol 1, hcol 2]
  ring

/-- Every steady state projects to a root, including at matrices of rank below three. -/
theorem orbit7774721_eval_eq_zero_of_ss (axis : Species) {p q r : ℝ} {s : State}
    (hf : f (orbit7774721Rates p q r) s = (0, 0, 0)) :
    (orbit7774721Eliminant axis p q r).eval (coord s axis) = 0 := by
  rw [orbit7774721_eval_eliminant]
  have h := orbit7774721_matrix_mulVec axis p q r s
  have hzero : coord (0, 0, 0) = 0 := by
    funext i
    fin_cases i <;> rfl
  rw [hf, hzero] at h
  fin_cases axis
  · exact segreEliminant_eq_zero_of_mulVec _ s.2.1 s.2.2 h
  · exact segreEliminant_eq_zero_of_mulVec _ s.1 s.2.2 h
  · exact segreEliminant_eq_zero_of_mulVec _ s.1 s.2.1 h

private theorem orbit7774721_eq_of_same_z {p q r x y x' y' z : ℝ}
    (hr : 0 < r) (hz : 0 < z)
    (hf : f (orbit7774721Rates p q r) (x, y, z) = (0, 0, 0))
    (hf' : f (orbit7774721Rates p q r) (x', y', z) = (0, 0, 0)) :
    (x, y, z) = (x', y', z) := by
  let d := 3 + 2 * (q + r) * z - 4 * q * r * z ^ 2
  have solve (a b : ℝ) (h : f (orbit7774721Rates p q r) (a, b, z) = (0, 0, 0)) :
      d * a = -(z + 2) * (1 + 2 * r * z) ∧ d * b = -(z + 2) * (1 + 2 * q * z) := by
    rw [orbit7774721_f, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨h₁, h₂, h₃⟩ := h
    have hdiff : (1 + 2 * r * z) * b - (1 + 2 * q * z) * a = 0 := by
      linear_combination h₁ - h₂
    have hsum : (1 - 2 * q * z) * a + 2 * b + (z + 2) = 0 := by
      linear_combination h₁ + h₃
    dsimp only [d]
    constructor
    · linear_combination (1 + 2 * r * z) * hsum - 2 * hdiff
    · linear_combination (1 + 2 * q * z) * hsum + (1 - 2 * q * z) * hdiff
  obtain ⟨hx, hy⟩ := solve x y hf
  obtain ⟨hx', hy'⟩ := solve x' y' hf'
  have hd : d ≠ 0 := by
    intro hd
    have hpos : 0 < (z + 2) * (1 + 2 * r * z) := by positivity
    have hneg : -(z + 2) * (1 + 2 * r * z) < 0 := by
      rw [neg_mul]
      exact neg_neg_of_pos hpos
    exact hneg.ne (by simpa [hd] using hx.symm)
  exact Prod.ext (mul_left_cancel₀ hd (hx.trans hx'.symm))
    (Prod.ext (mul_left_cancel₀ hd (hy.trans hy'.symm)) rfl)

private theorem orbit7774721_ss_swap_xz {p q r x y z : ℝ}
    (hf : f (orbit7774721Rates p q r) (x, y, z) = (0, 0, 0)) :
    f (orbit7774721Rates r q p) (z, y, x) = (0, 0, 0) := by
  simp only [orbit7774721_f, Prod.mk.injEq] at hf ⊢
  obtain ⟨h₁, h₂, h₃⟩ := hf
  exact ⟨by linear_combination h₃, by linear_combination h₂, by linear_combination h₁⟩

private theorem orbit7774721_ss_swap_yz {p q r x y z : ℝ}
    (hf : f (orbit7774721Rates p q r) (x, y, z) = (0, 0, 0)) :
    f (orbit7774721Rates q p r) (x, z, y) = (0, 0, 0) := by
  simp only [orbit7774721_f, Prod.mk.injEq] at hf ⊢
  obtain ⟨h₁, h₂, h₃⟩ := hf
  exact ⟨by linear_combination h₁, by linear_combination h₃, by linear_combination h₂⟩

/-- Each coordinate identifies a positive steady state uniquely. -/
theorem orbit7774721_coord_injOn (axis : Species) {p q r : ℝ} (hp : 0 < p) (hr : 0 < r) :
    Set.InjOn (fun s : State => coord s axis)
      {s | Positive s ∧ f (orbit7774721Rates p q r) s = (0, 0, 0)} := by
  intro ⟨x, y, z⟩ hu ⟨x', y', z'⟩ hv heq
  obtain ⟨hpos, hf⟩ := hu
  obtain ⟨_, hf'⟩ := hv
  fin_cases axis
  · change x = x' at heq
    subst x'
    have h := orbit7774721_eq_of_same_z hp hpos.1
      (orbit7774721_ss_swap_xz hf) (orbit7774721_ss_swap_xz hf')
    exact congrArg (fun s : State => (s.2.2, s.2.1, s.1)) h
  · change y = y' at heq
    subst y'
    have h := orbit7774721_eq_of_same_z hr hpos.2.1
      (orbit7774721_ss_swap_yz hf) (orbit7774721_ss_swap_yz hf')
    exact congrArg (fun s : State => (s.1, s.2.2, s.2.1)) h
  · change z = z' at heq
    subst z'
    exact orbit7774721_eq_of_same_z hr hpos.2.2 hf hf'

theorem orbit7774721_eliminant_natDegree_le (axis : Species) (p q r : ℝ) :
    (orbit7774721Eliminant axis p q r).natDegree ≤ 5 := by
  unfold orbit7774721Eliminant
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ i.isLt)

private theorem coeff_three_pos_of_five_pos_roots {P : ℝ[X]} (hdegree : P.natDegree ≤ 5)
    (hlead : 0 < P.coeff 5) {t : Fin 5 → ℝ} (hinj : Function.Injective t)
    (hpos : ∀ i, 0 < t i) (hroot : ∀ i, P.eval (t i) = 0) : 0 < P.coeff 3 := by
  have hdegree' : P.natDegree = 5 := le_antisymm hdegree (le_natDegree_of_ne_zero hlead.ne')
  have hnonzero : P ≠ 0 := by
    intro h
    simp [h] at hlead
  let roots := Finset.univ.map (⟨t, hinj⟩ : Fin 5 ↪ ℝ)
  have hroots : ∀ x ∈ roots, P.eval x = 0 := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    exact hroot i
  have hsize : roots.card = 5 := by simp [roots]
  have hall := P.roots_eq_of_natDegree_le_card_of_ne_zero hroots (hsize.symm ▸ hdegree) hnonzero
  have hcard : P.roots.card = P.natDegree := by rw [hall, hdegree', ← hsize]; rfl
  -- Vieta expresses the cubic coefficient as the leading coefficient times e₂.
  have he₂ : 0 < P.roots.esymm 2 := by
    rw [hall]
    change 0 < ((Finset.univ : Finset (Fin 5)).val.map t).esymm 2
    rw [Finset.esymm_map_val]
    exact Finset.sum_pos (fun s _ => Finset.prod_pos (fun i _ => hpos i))
      (Finset.powersetCard_nonempty.mpr (by decide))
  have hcoeff := coeff_eq_esymm_roots_of_card hcard (k := 3) (by omega)
  rw [hdegree'] at hcoeff
  norm_num at hcoeff
  rw [hcoeff]
  exact mul_pos (by simpa only [leadingCoeff, hdegree'] using hlead) he₂

/-- The normalized orbit has no five distinct positive steady states for any
positive values of the three remaining rates. -/
theorem orbit7774721_no_five_positive_steady_states {p q r : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) :
    ¬ ∃ s : Fin 5 → State, Function.Injective s ∧
      ∀ i, Positive (s i) ∧ f (orbit7774721Rates p q r) (s i) = (0, 0, 0) := by
  rintro ⟨s, hinj, hss⟩
  apply orbit7774721_checked_cubic_certificate hp hq hr
  intro axis
  exact (coeff_three_pos_of_five_pos_roots
    (orbit7774721_eliminant_natDegree_le axis p q r)
    (orbit7774721_eliminant_coeff_five_pos axis hp hq hr)
    (fun _ _ h => hinj (orbit7774721_coord_injOn axis hp hr (hss _) (hss _) h))
    (fun i => (positive_iff_coord _).mp (hss i).1 axis)
    (fun i => orbit7774721_eval_eq_zero_of_ss axis (hss i).2))

/-- Translate an archive source mask to its Lean reactant index.
Only C and AB exchange positions. -/
def archiveReactantIndex : Reactant ≃ Reactant := Equiv.swap 3 4

/-- The archived reaction list indexed by Lean source order. -/
def orbit7774721SourceReaction (s : Reactant) : StdReaction :=
  orbit7774721Reaction (archiveReactantIndex s)

theorem orbit7774721_source_indexed : IsSourceIndexed orbit7774721SourceReaction := by
  intro s
  fin_cases s <;> rfl

private theorem orbit7774721_source_rates_eq_archive (κ : Fin 7 → ℝ) :
    liftRates orbit7774721SourceReaction (fun s => κ (archiveReactantIndex s)) =
      liftRates orbit7774721Reaction κ := by
  funext e
  exact archiveReactantIndex.sum_comp (fun i => if e = orbit7774721Reaction i then κ i else 0)

/-- Orbit 7774721 has no five distinct positive steady states for any positive
physical rate assignment in archive order ∅, A, B, AB, C, AC, BC. -/
theorem orbit7774721_no_five_positive_steady_states_physical {κ : Fin 7 → ℝ}
    (hκ : ∀ i, 0 < κ i) :
    ¬ ∃ s : Fin 5 → State, Function.Injective s ∧
      ∀ i, Positive (s i) ∧ f (liftRates orbit7774721Reaction κ) (s i) = (0, 0, 0) := by
  let k : Reactant → ℝ := fun s => κ (archiveReactantIndex s)
  have hk (s : Reactant) : 0 < k s := hκ _
  let k' := normalizedSourceRates k
  have harchive : liftRates orbit7774721SourceReaction k = liftRates orbit7774721Reaction κ :=
    orbit7774721_source_rates_eq_archive κ
  have hnormalized :
      liftRates orbit7774721SourceReaction k' = orbit7774721Rates (k' 4) (k' 5) (k' 6) := by
    have horder : k' = fun i => (![1, 1, 1, k' 4, 1, k' 5, k' 6] : Fin 7 → ℝ)
        (archiveReactantIndex i) := by
      dsimp only [k']
      rw [normalizedSourceRates_eq hk]
      funext i
      fin_cases i <;> rfl
    conv_lhs => rw [horder]
    exact orbit7774721_source_rates_eq_archive _
  rintro ⟨s, hinj, hss⟩
  let e := (sourceRateSteadyStateEquiv orbit7774721_source_indexed hk).symm
  have hphysical (i : Fin 5) :
      Positive (s i) ∧ f (liftRates orbit7774721SourceReaction k) (s i) = (0, 0, 0) := by
    rw [harchive]
    exact hss i
  let t (i : Fin 5) := e ⟨s i, hphysical i⟩
  apply orbit7774721_no_five_positive_steady_states
    (normalizedSourceRates_pos hk 4) (normalizedSourceRates_pos hk 5)
    (normalizedSourceRates_pos hk 6)
  refine ⟨fun i => (t i).val, ?_, ?_⟩
  · intro i j h
    exact hinj (congrArg Subtype.val (e.injective (Subtype.ext h)))
  · intro i
    rw [← hnormalized]
    exact (t i).property

end ZeroOneCRNT
