module

public import ZeroOneCRNT.StabilityCeilingGraph
public import ZeroOneCRNT.SpeciesRelabeling

set_option linter.style.header false

/-! Order-convexity tests for the positive graph domain. -/

@[expose] public section

namespace ZeroOneCRNT.StabilityCeilingConnectivity

open Set StabilityCeilingFiber StabilityCeilingGraph

def positiveDomain (H : ℝ → ℝ) : Set ℝ := {z | 0 < z ∧ 0 < H z}
def negativeDomain (H : ℝ → ℝ) : Set ℝ := {z | 0 < z ∧ H z < 0}

theorem sign_domains_of_monotone {H : ℝ → ℝ} (hm : MonotoneOn H (Ioi 0)) :
    OrdConnected (positiveDomain H) ∧ OrdConnected (negativeDomain H) := by
  constructor
  · apply ordConnected_of_Ioo
    intro a ha b _ _ z hz
    have hzpos := ha.1.trans hz.1
    exact ⟨hzpos, ha.2.trans_le (hm ha.1 hzpos hz.1.le)⟩
  · apply ordConnected_of_Ioo
    intro a ha b hb _ z hz
    have hzpos := ha.1.trans hz.1
    exact ⟨hzpos, (hm hzpos hb.1 hz.2.le).trans_lt hb.2⟩

theorem affine_sign_domains (a b : ℝ) :
    OrdConnected (positiveDomain (fun z => a + b * z)) ∧
      OrdConnected (negativeDomain (fun z => a + b * z)) := by
  by_cases hb : 0 ≤ b
  · apply sign_domains_of_monotone
    intro x _ y _ hxy
    exact add_le_add_right (mul_le_mul_of_nonneg_left hxy hb) a
  · have hm : MonotoneOn (fun z => -a + (-b) * z) (Ioi 0) := by
      intro x _ y _ hxy
      exact add_le_add_right (mul_le_mul_of_nonneg_left hxy (neg_nonneg.mpr (le_of_not_ge hb))) (-a)
    obtain ⟨hneg, hpos⟩ := sign_domains_of_monotone hm
    have he : (fun z => -a + (-b) * z) = fun z => -(a + b * z) := by funext z; ring
    rw [he] at hneg hpos
    exact ⟨by simpa only [negativeDomain, positiveDomain, neg_lt_zero] using hpos,
      by simpa only [negativeDomain, positiveDomain, neg_pos] using hneg⟩

/-- If the positive superlevel set of a quadratic splits within the positive
axis, its constant coefficient is strictly positive. This includes the case
of a double root separating the two intervals. -/
theorem quadratic_pos_at_zero_of_disconnected {H : ℝ → ℝ} {a b c : ℝ}
    (hpoly : ∀ z, H z = a * z ^ 2 + b * z + c)
    (hbad : ¬ OrdConnected (positiveDomain H)) : 0 < H 0 := by
  by_contra! h0
  apply hbad
  apply ordConnected_of_Ioo
  intro x hx z hz _ y hy
  have hypos := hx.1.trans hy.1
  refine ⟨hypos, ?_⟩
  by_contra! hny
  have hchord : 0 < (y - x) * H z + (z - y) * H x - (z - x) * H y :=
    sub_pos.mpr ((mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hy.1.trans hy.2).le) hny).trans_lt
      (add_pos (mul_pos (sub_pos.mpr hy.1) hz.2) (mul_pos (sub_pos.mpr hy.2) hx.2)))
  have hchordEq : (y - x) * H z + (z - y) * H x - (z - x) * H y =
      a * ((z - x) * (y - x) * (z - y)) := by rw [hpoly x, hpoly y, hpoly z]; ring
  have ha : 0 < a := by
    by_contra! ha
    rw [hchordEq] at hchord
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg ha
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr (hy.1.trans hy.2).le)
        (sub_nonneg.mpr hy.1.le)) (sub_nonneg.mpr hy.2.le)))) hchord
  have hbase : (y - x) * H 0 = y * H x - x * H y + a * x * y * (y - x) := by
    rw [hpoly 0, hpoly x, hpoly y]; ring
  have hleft := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hy.1.le) h0
  have hsub := (mul_nonpos_of_nonneg_of_nonpos hx.1.le hny).trans_lt (mul_pos hypos hx.2)
  have hright : 0 < y * H x - x * H y + a * x * y * (y - x) :=
    add_pos (sub_pos.mpr hsub)
      (mul_pos (mul_pos (mul_pos ha hx.1) hypos) (sub_pos.mpr hy.1))
  exact (not_lt_of_ge hleft) (hbase.symm ▸ hright)

private theorem uniform_affine (p : Coeff21) (i : Species) (j k : Fin 7) :
    (fun z : ℝ => row p i j + row p i k * z) = 0 ∨
      positiveOnAxis (fun z => row p i j + row p i k * z) :=
  affine_zero_or_positive (p.nonneg _ _) (p.nonneg _ _)

private theorem uniform_const (p : Coeff21) (i : Species) (j : Fin 7) :
    (fun _ : ℝ => row p i j) = 0 ∨ positiveOnAxis (fun _ => row p i j) := by
  simpa only [zero_mul, add_zero] using affine_zero_or_positive
    (a := row p i j) (p.nonneg _ _) (b := 0) (by simp)

private theorem ordered_pos_domain_of_uniform {f : ℝ → ℝ}
    (h : f = 0 ∨ positiveOnAxis f) : OrdConnected (positiveDomain f) := by
  rcases h with rfl | hf
  · have he : positiveDomain (0 : ℝ → ℝ) = ∅ := by ext x; simp [positiveDomain]
    rw [he]
    infer_instance
  · have he : positiveDomain f = Ioi 0 := by
      ext x
      exact ⟨fun hx => hx.1, fun hx => ⟨hx, hf _ hx⟩⟩
    rw [he]
    infer_instance

private theorem zero_factor_at_one {f g : ℝ → ℝ} (h : f 1 * g 1 = 0)
    (hf : f = 0 ∨ positiveOnAxis f) (hg : g = 0 ∨ positiveOnAxis g) : f = 0 ∨ g = 0 := by
  rcases hf with hf | hf
  · exact Or.inl hf
  rcases hg with hg | hg
  · exact Or.inr hg
  exact ((mul_pos (hf 1 zero_lt_one) (hg 1 zero_lt_one)).ne' h).elim

/-- On the `K₂=0` branch, a disconnected graph needs both shared-source
losses to vanish. The consumption hypothesis is for the second physical row. -/
theorem K2_zero_disconnected_forces_no_shared_losses (p : Coeff21)
    (hk₂ : (K2 ∘ ofCoeff21 p) = 0) (hcons : 0 < row p 1 4 + row p 1 6 + row p 1 5)
    (hbad : ¬ OrdConnected (negativeDomain (H ∘ ofCoeff21 p))) :
    row p 0 5 = 0 ∧ row p 1 5 = 0 := by
  let α := row p 0 5
  let β := row p 1 5
  let E := fun z : ℝ => row p 1 4 + row p 1 6 * z
  let P := fun z : ℝ => row p 0 1 + row p 0 3 * z
  have hα : 0 ≤ α := p.nonneg _ _
  have hβ : 0 ≤ β := p.nonneg _ _
  have hp1 : 0 ≤ P 1 := add_nonneg (p.nonneg _ _) (mul_nonneg (p.nonneg _ _) zero_le_one)
  have he1 : 0 ≤ E 1 := add_nonneg (p.nonneg _ _) (mul_nonneg (p.nonneg _ _) zero_le_one)
  have hsum : α * E 1 + β * P 1 = 0 := congrFun hk₂ 1
  have hαE : α * E 1 = 0 := by linarith only [hsum, mul_nonneg hα he1, mul_nonneg hβ hp1]
  have hβP : β * P 1 = 0 := by linarith only [hsum, mul_nonneg hα he1, mul_nonneg hβ hp1]
  have hE (ha : α ≠ 0) : E = 0 := by
    rcases uniform_affine p 1 4 6 with he | he
    · exact he
    have heq := (mul_eq_zero.mp hαE).resolve_left ha
    exact ((he 1 zero_lt_one).ne' heq).elim
  have hP (hb : β ≠ 0) : P = 0 := by
    rcases uniform_affine p 0 1 3 with hp | hp
    · exact hp
    have heq := (mul_eq_zero.mp hβP).resolve_left hb
    exact ((hp 1 zero_lt_one).ne' heq).elim
  rcases eq_or_lt_of_le hα with hα₀ | hαp
  · rcases eq_or_lt_of_le hβ with hβ₀ | hβp
    · exact ⟨hα₀.symm, hβ₀.symm⟩
    · have heq : (fun z => -H (ofCoeff21 p z)) =
          E * (fun z => row p 0 4 + row p 0 6 * z) + (fun _ => β) *
            (fun z => row p 0 0 + row p 0 2 * z) := by
        funext z
        have hPz : P z = 0 := congrFun (hP hβp.ne') z
        change -( (row p 1 0 + row p 1 2 * z) * α +
          (row p 1 1 + row p 1 3 * z) * P z - E z * (row p 0 4 + row p 0 6 * z) -
          β * (row p 0 0 + row p 0 2 * z)) = _
        rw [← hα₀, hPz]
        simp only [mul_zero, zero_add, zero_sub, Pi.add_apply, Pi.mul_apply]
        ring
      have hu := add_zero_or_positive
        (mul_zero_or_positive (uniform_affine p 1 4 6) (uniform_affine p 0 4 6))
        (mul_zero_or_positive (uniform_const p 1 5) (uniform_affine p 0 0 2))
      rw [← heq] at hu
      exfalso
      exact hbad (by simpa [negativeDomain, positiveDomain] using ordered_pos_domain_of_uniform hu)
  · have hEz : E = 0 := hE hαp.ne'
    have hE1 : E 1 = 0 := congrFun hEz 1
    have hβp : 0 < β := by
      have hcons' : 0 < E 1 + β := by simpa only [E, mul_one, β] using hcons
      simpa [hE1] using hcons'
    have heq : (H ∘ ofCoeff21 p) = fun z =>
        (row p 1 0 * α - β * row p 0 0) + (row p 1 2 * α - β * row p 0 2) * z := by
      funext z
      have hPz : P z = 0 := congrFun (hP hβp.ne') z
      have hEz' : E z = 0 := congrFun hEz z
      change (row p 1 0 + row p 1 2 * z) * α + (row p 1 1 + row p 1 3 * z) * P z -
        E z * (row p 0 4 + row p 0 6 * z) - β * (row p 0 0 + row p 0 2 * z) = _
      rw [hPz, hEz']
      ring
    rw [heq] at hbad
    exact (hbad (affine_sign_domains _ _).2).elim

/-- On the `K₀=0` branch a disconnected graph forces absent fixed-coordinate
production in both rows, and mutual production at the singleton sources. -/
theorem K0_zero_disconnected_forces_mutual_production (p : Coeff21)
    (hk₀ : (K0 ∘ ofCoeff21 p) = 0)
    (hbad : ¬ OrdConnected (positiveDomain (H ∘ ofCoeff21 p))) :
    (fun z => (ofCoeff21 p z).A) = 0 ∧ (fun z => (ofCoeff21 p z).C) = 0 ∧
      0 < row p 0 1 ∧ 0 < row p 1 1 := by
  let A := fun z : ℝ => row p 0 0 + row p 0 2 * z
  let C := fun z : ℝ => row p 1 0 + row p 1 2 * z
  let D := fun z : ℝ => row p 0 4 + row p 0 6 * z
  let E := fun z : ℝ => row p 1 4 + row p 1 6 * z
  let P := fun z : ℝ => row p 0 1 + row p 0 3 * z
  let Q := fun z : ℝ => row p 1 1 + row p 1 3 * z
  let α := row p 0 5
  let β := row p 1 5
  have hnn (i : Species) (j k : Fin 7) {z : ℝ} (hz : 0 ≤ z) :
      0 ≤ row p i j + row p i k * z := add_nonneg (p.nonneg _ _) (mul_nonneg (p.nonneg _ _) hz)
  have hsum : C 1 * D 1 + Q 1 * A 1 = 0 := congrFun hk₀ 1
  have hnCD : 0 ≤ C 1 * D 1 := mul_nonneg (hnn 1 0 2 zero_le_one) (hnn 0 4 6 zero_le_one)
  have hnQA : 0 ≤ Q 1 * A 1 := mul_nonneg (hnn 1 1 3 zero_le_one) (hnn 0 0 2 zero_le_one)
  have hCD : C = 0 ∨ D = 0 := zero_factor_at_one (by linarith only [hsum, hnCD, hnQA])
    (uniform_affine p 1 0 2) (uniform_affine p 0 4 6)
  have hQA : Q = 0 ∨ A = 0 := zero_factor_at_one (by linarith only [hsum, hnCD, hnQA])
    (uniform_affine p 1 1 3) (uniform_affine p 0 0 2)
  have hH (z : ℝ) : H (ofCoeff21 p z) = C z * α + Q z * P z - E z * D z - β * A z := rfl
  rcases hCD with hC | hD <;> rcases hQA with hQ | hA
  · exfalso
    apply hbad
    apply ordConnected_of_Ioo
    intro x hx y _ _ _ _
    have hg : H (ofCoeff21 p x) ≤ 0 := by
      rw [hH, congrFun hC x, congrFun hQ x, Pi.zero_apply, zero_mul, zero_mul, zero_add, zero_sub]
      exact sub_nonpos.mpr ((neg_nonpos.mpr
        (mul_nonneg (hnn 1 4 6 hx.1.le) (hnn 0 4 6 hx.1.le))).trans
        (mul_nonneg (p.nonneg 1 (rowReactant 1 5)) (hnn 0 0 2 hx.1.le)))
    exact (not_lt_of_ge hg hx.2).elim
  · have hshape (z : ℝ) : H (ofCoeff21 p z) = Q z * P z - E z * D z := by
      simp [hH, congrFun hC z, congrFun hA z]
    have hpoly (z : ℝ) : H (ofCoeff21 p z) =
        (row p 1 3 * row p 0 3 - row p 1 6 * row p 0 6) * z ^ 2 +
        (row p 1 1 * row p 0 3 + row p 1 3 * row p 0 1 -
          row p 1 4 * row p 0 6 - row p 1 6 * row p 0 4) * z +
        (row p 1 1 * row p 0 1 - row p 1 4 * row p 0 4) := by
      rw [hshape]
      dsimp [Q, P, E, D]
      ring
    have hh := quadratic_pos_at_zero_of_disconnected hpoly hbad
    have hprod : 0 < row p 1 1 * row p 0 1 := by
      change 0 < H (ofCoeff21 p 0) at hh
      rw [hpoly 0] at hh
      simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero, zero_add] at hh
      exact (mul_nonneg (p.nonneg 1 (rowReactant 1 4)) (p.nonneg 0 (rowReactant 0 4))).trans_lt
        (sub_pos.mp hh)
    rcases mul_pos_iff.mp hprod with ⟨hq, hp⟩ | ⟨hq, _⟩
    · exact ⟨hA, hC, hp, hq⟩
    · exact ((not_lt_of_ge (p.nonneg 1 (rowReactant 1 1))) hq).elim
  · have heq : (H ∘ ofCoeff21 p) = fun z =>
        (row p 1 0 * α - β * row p 0 0) + (row p 1 2 * α - β * row p 0 2) * z := by
      funext z
      change H (ofCoeff21 p z) = _
      rw [hH, congrFun hD z, congrFun hQ z]
      dsimp [A, C]
      ring
    rw [heq] at hbad
    exact (hbad (affine_sign_domains _ _).1).elim
  · have heq : (H ∘ ofCoeff21 p) = C * (fun _ => α) + Q * P := by
      funext z
      change H (ofCoeff21 p z) = _
      simp [hH, congrFun hD z, congrFun hA z]
    have hu := add_zero_or_positive
      (mul_zero_or_positive (uniform_affine p 1 0 2) (uniform_const p 0 5))
      (mul_zero_or_positive (uniform_affine p 1 1 3) (uniform_affine p 0 1 3))
    rw [heq] at hbad
    exact (hbad (ordered_pos_domain_of_uniform hu)).elim

/-- Map a species index in the order `(y,z,x)` to its original index. -/
def rotateSpecies : Equiv.Perm Species := (Equiv.swap 0 1).trans (Equiv.swap 0 2)

/-- Cyclically reorder both the equations and the source species. -/
def rotate (p : Coeff21) : Coeff21 where
  coeff i r := p.coeff (rotateSpecies i) (relabelReactant rotateSpecies r)
  nonneg i r := p.nonneg (rotateSpecies i) (relabelReactant rotateSpecies r)

/-- The cyclic coefficient permutation is a relabeling of the physical field. -/
theorem rotate_f21 (p : Coeff21) (u : State) :
    f21 (rotate p) (relabelState rotateSpecies.symm u) =
      relabelState rotateSpecies.symm (f21 p u) := by
  apply state_ext
  intro i
  simp only [relabelState_coord, Equiv.symm_symm, f21, coord_fromCoords]
  conv_rhs => rw [← Equiv.sum_comp (relabelReactant rotateSpecies)]
  apply Finset.sum_congr rfl
  intro r _
  have hs : signed (rotate p) i r =
      signed p (rotateSpecies i) (relabelReactant rotateSpecies r) := by
    simp [signed, consumes, rotate]
    rfl
  have hu : relabelState rotateSpecies (relabelState rotateSpecies.symm u) = u := by
    apply state_ext
    intro j
    simp
  have hm := relabel_monomial rotateSpecies r (relabelState rotateSpecies.symm u)
  rw [hu] at hm
  rw [hs, hm]

private theorem rotate_three (p : Coeff21) : rotate (rotate (rotate p)) = p := by
  apply Coeff21.ext
  funext i r
  have hi : ∀ k, rotateSpecies (rotateSpecies (rotateSpecies k)) = k := by decide
  have hr : ∀ r, relabelReactant rotateSpecies
      (relabelReactant rotateSpecies (relabelReactant rotateSpecies r)) = r := by decide
  simp only [rotate, hi, hr]

private def swapRowAxes (k : Fin 7) : Fin 7 := ![0, 2, 1, 3, 4, 6, 5] k

private theorem row_rotate0 (p : Coeff21) (k : Fin 7) :
    row (rotate p) 0 k = row p 1 (swapRowAxes k) := by fin_cases k <;> rfl

private theorem row_rotate1 (p : Coeff21) (k : Fin 7) :
    row (rotate p) 1 k = row p 2 (swapRowAxes k) := by fin_cases k <;> rfl

private theorem row_rotate2 (p : Coeff21) (k : Fin 7) :
    row (rotate p) 2 k = row p 0 k := by fin_cases k <;> rfl

/-- At the unit state, each row has a production and a consumption term. -/
def AllRowsBothSigns (p : Coeff21) : Prop :=
  ∀ i, 0 < numerator (row p i) 1 1 ∧ 0 < denominator (row p i) 1 1

/-- Cyclically reordering the species preserves the two sign groups in each row. -/
theorem bothSigns_rotate (p : Coeff21) (h : AllRowsBothSigns p) :
    AllRowsBothSigns (rotate p) := by
  intro i
  fin_cases i
  · simpa [numerator, denominator, row_rotate0, swapRowAxes, add_assoc, add_comm,
      add_left_comm] using h 1
  · simpa [numerator, denominator, row_rotate1, swapRowAxes, add_assoc, add_comm,
      add_left_comm] using h 2
  · change 0 < numerator (row (rotate p) 2) 1 1 ∧ 0 < denominator (row (rotate p) 2) 1 1
    rw [show row (rotate p) 2 = row p 0 from funext (row_rotate2 p)]
    exact h 0

/-- A row with both sign groups at the unit state has strictly positive
production and consumption factors at every positive pair of coordinates. -/
theorem signed_groups_positive (p : Coeff21) (h : AllRowsBothSigns p)
    (i : Species) {v w : ℝ} (hv : 0 < v) (hw : 0 < w) :
    0 < numerator (row p i) v w ∧ 0 < denominator (row p i) v w := by
  have hnn (k : Fin 7) : 0 ≤ row p i k := p.nonneg _ _
  obtain ⟨hp, hd⟩ := h i
  simp only [numerator, denominator, mul_one] at hp hd
  have hP : 0 < row p i 0 ∨ 0 < row p i 1 ∨ 0 < row p i 2 ∨ 0 < row p i 3 := by
    by_contra! hP
    linarith only [hp, hP.1, hP.2.1, hP.2.2.1, hP.2.2.2]
  have hD : 0 < row p i 4 ∨ 0 < row p i 5 ∨ 0 < row p i 6 := by
    by_contra! hD
    linarith only [hd, hD.1, hD.2.1, hD.2.2]
  constructor
  · have h1 := mul_nonneg (hnn 1) hv.le
    have h2 := mul_nonneg (hnn 2) hw.le
    have h3 := mul_nonneg (mul_nonneg (hnn 3) hv.le) hw.le
    unfold numerator
    rcases hP with hP | hP | hP | hP
    · linarith only [hP, h1, h2, h3]
    · linarith only [hnn 0, mul_pos hP hv, h2, h3]
    · linarith only [hnn 0, h1, mul_pos hP hw, h3]
    · linarith only [hnn 0, h1, h2, mul_pos (mul_pos hP hv) hw]
  · have h5 := mul_nonneg (hnn 5) hv.le
    have h6 := mul_nonneg (hnn 6) hw.le
    unfold denominator
    rcases hD with hD | hD | hD
    · linarith only [hD, h5, h6]
    · linarith only [hnn 4, mul_pos hD hv, h6]
    · linarith only [hnn 4, h5, mul_pos hD hw]

def ConnectedOrExceptional (p : Coeff21) : Prop :=
  ((K0 ∘ ofCoeff21 p) = 0 ∧ (K2 ∘ ofCoeff21 p) = 0) ∨
    ∃ g : PositiveGraph p, OrdConnected g.domain

private def BadPositive (p : Coeff21) : Prop :=
  (fun z => (ofCoeff21 p z).A) = 0 ∧ (fun z => (ofCoeff21 p z).C) = 0 ∧
    0 < row p 0 1 ∧ 0 < row p 1 1 ∧ ¬ OrdConnected (positiveDomain (H ∘ ofCoeff21 p))

private def BadNegative (p : Coeff21) : Prop :=
  row p 0 5 = 0 ∧ row p 1 5 = 0 ∧ ¬ OrdConnected (negativeDomain (H ∘ ofCoeff21 p))

private theorem bad_of_no_connectedOrExceptional (p : Coeff21) (hp : AllRowsBothSigns p)
    (h : ¬ ConnectedOrExceptional p) : BadPositive p ∨ BadNegative p := by
  have hN (y z : ℝ) (hy : 0 < y) (hz : 0 < z) : 0 < N1 p y z :=
    (signed_groups_positive p hp 0 hy hz).1
  have hD (y z : ℝ) (hy : 0 < y) (hz : 0 < z) : 0 < D1 p y z := by
    simpa [D1, denominatorPoly, Bilinear.eval, denominator] using
      (signed_groups_positive p hp 0 hy hz).2
  obtain ⟨h₀, h₂⟩ := K0_K2_zero_or_positive p
  rcases h₀ with h₀ | h₀ <;> rcases h₂ with h₂ | h₂
  · exact (h (Or.inl ⟨h₀, h₂⟩)).elim
  · obtain ⟨g, hg⟩ := exists_graph_of_K0_zero p hN hD h₀ h₂
    have hbad : ¬ OrdConnected (positiveDomain (H ∘ ofCoeff21 p)) :=
      fun hb => h (Or.inr ⟨g, hg ▸ hb⟩)
    obtain ⟨hA, hC, hP, hQ⟩ := K0_zero_disconnected_forces_mutual_production p h₀ hbad
    exact Or.inl ⟨hA, hC, hP, hQ, hbad⟩
  · obtain ⟨g, hg⟩ := exists_graph_of_K2_zero p hN hD h₀ h₂
    have hbad : ¬ OrdConnected (negativeDomain (H ∘ ofCoeff21 p)) :=
      fun hb => h (Or.inr ⟨g, hg ▸ hb⟩)
    have hc : 0 < row p 1 4 + row p 1 6 + row p 1 5 := by
      simpa [denominator, add_assoc, add_comm, add_left_comm] using (hp 1).2
    obtain ⟨hα, hβ⟩ := K2_zero_disconnected_forces_no_shared_losses p h₂ hc hbad
    exact Or.inr ⟨hα, hβ, hbad⟩
  · obtain ⟨g, hg⟩ := exists_graph_full_axis p hN hD h₀ h₂
    exact (h (Or.inr ⟨g, hg ▸ inferInstanceAs (OrdConnected (Ioi (0 : ℝ)))⟩)).elim

private theorem H_monotone_of_constant_losses (p : Coeff21)
    (hd : row p 0 6 = 0) (he : row p 1 6 = 0)
    (hA : ∀ z, (ofCoeff21 p z).beta * (ofCoeff21 p z).A = 0)
    (hC : ∀ z, (ofCoeff21 p z).C * (ofCoeff21 p z).alpha = 0) :
    MonotoneOn (H ∘ ofCoeff21 p) (Ioi 0) := by
  have hshape (z : ℝ) : H (ofCoeff21 p z) =
      (row p 1 1 + row p 1 3 * z) * (row p 0 1 + row p 0 3 * z) - row p 1 4 * row p 0 4 := by
    unfold H
    rw [hA z, hC z]
    simp [ofCoeff21, hd, he]
  intro x hx y _ hxy
  change H (ofCoeff21 p x) ≤ H (ofCoeff21 p y)
  rw [hshape, hshape]
  have hn (i : Species) : 0 ≤ row p i 1 + row p i 3 * x :=
    add_nonneg (p.nonneg _ _) (mul_nonneg (p.nonneg _ _) hx.le)
  have hm (i : Species) : row p i 1 + row p i 3 * x ≤ row p i 1 + row p i 3 * y :=
    add_le_add_right (mul_le_mul_of_nonneg_left hxy (p.nonneg _ _)) _
  exact sub_le_sub_right (mul_le_mul (hm 1) (hm 0) (hn 0) ((hn 1).trans (hm 1))) _

private theorem no_badPositive_of_other_bad (p : Coeff21)
    (h₁ : BadPositive (rotate p) ∨ BadNegative (rotate p))
    (h₂ : BadPositive (rotate (rotate p)) ∨ BadNegative (rotate (rotate p))) : ¬ BadPositive p := by
  rintro ⟨hA, hC, hP, hQ, hbad⟩
  have hb₁ : BadNegative (rotate p) := h₁.resolve_left fun hb => by
    have e : row p 1 0 + row p 1 1 * 1 = 0 := congrFun hb.1 1
    have hc : 0 ≤ row p 1 0 := p.nonneg _ _
    rw [mul_one] at e
    linarith only [e, hQ, hc]
  have hb₂ : BadNegative (rotate (rotate p)) := h₂.resolve_left fun hb => by
    have e : row p 0 0 + row p 0 1 * 1 = 0 := congrFun hb.2.1 1
    have ha : 0 ≤ row p 0 0 := p.nonneg _ _
    rw [mul_one] at e
    linarith only [e, hP, ha]
  have hm := H_monotone_of_constant_losses p hb₂.2.1 hb₁.1
    (fun z => by rw [show (ofCoeff21 p z).A = 0 from congrFun hA z, mul_zero])
    (fun z => by rw [show (ofCoeff21 p z).C = 0 from congrFun hC z, zero_mul])
  exact hbad (sign_domains_of_monotone hm).1

/-- The connected-graph or exceptional-fiber lemma, with the three cyclic
species orders displayed explicitly. -/
theorem exists_connected_or_exceptional (p : Coeff21) (hp : AllRowsBothSigns p) :
    ConnectedOrExceptional p ∨ ConnectedOrExceptional (rotate p) ∨
      ConnectedOrExceptional (rotate (rotate p)) := by
  by_contra! hn
  have hp₁ := bothSigns_rotate p hp
  have h₀ := bad_of_no_connectedOrExceptional p hp hn.1
  have h₁ := bad_of_no_connectedOrExceptional (rotate p) hp₁ hn.2.1
  have h₂ := bad_of_no_connectedOrExceptional (rotate (rotate p))
    (bothSigns_rotate (rotate p) hp₁) hn.2.2
  have h₀' : BadPositive (rotate (rotate (rotate p))) ∨
      BadNegative (rotate (rotate (rotate p))) := by simpa only [rotate_three] using h₀
  have h₁' : BadPositive (rotate (rotate (rotate (rotate p)))) ∨
      BadNegative (rotate (rotate (rotate (rotate p)))) := by simpa only [rotate_three] using h₁
  obtain ⟨hα, hβ, hbad⟩ := h₀.resolve_left (no_badPositive_of_other_bad p h₁ h₂)
  have hb₁ := h₁.resolve_left (no_badPositive_of_other_bad (rotate p) h₂ h₀')
  have hb₂ := h₂.resolve_left (no_badPositive_of_other_bad (rotate (rotate p)) h₀' h₁')
  have hm := H_monotone_of_constant_losses p hb₂.2.1 hb₁.1
    (fun z => by simp [ofCoeff21, hβ]) (fun z => by simp [ofCoeff21, hα])
  exact hbad (sign_domains_of_monotone hm).2

end ZeroOneCRNT.StabilityCeilingConnectivity
