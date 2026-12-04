module

public import ZeroOneCRNT.StabilityCeilingExceptionalTable
public import ZeroOneCRNT.StabilityCeilingGraphTable
public import ZeroOneCRNT.StabilityCeilingRotation
public import ZeroOneCRNT.StabilityCeilingZeroCases

set_option linter.style.header false

/-! Assembly of the two physical joint stability-table exclusions. -/

@[expose] public section

namespace ZeroOneCRNT.StabilityCeilingTableDispatch

open Set LowMixed StabilityCeilingDynamics StabilityCeilingFlow StabilityCeilingSingular
  StabilityCeilingJoint StabilityCeilingCounts StabilityCeilingGraphTable StabilityCeilingResidual
  StabilityCeilingConnectivity StabilityCeilingExceptionalTable StabilityCeilingRotation
  StabilityCeilingZeroCases

private def BothRows (p : Coeff21) : Prop :=
  let r := (regularPositiveEquilibria p).encard.toNat
  let s := (positiveAttractors p).encard.toNat
  admitted r s ∧ (AllRegular p → admittedAllRegular r s)

private theorem both_rows_of_zero {p : Coeff21}
    (h : (regularPositiveEquilibria p).encard = 0 ∧ (positiveAttractors p).encard = 0) :
    BothRows p := by
  simp [BothRows, h.1, h.2, admitted, admittedAllRegular]

private theorem rotation_preserves_both_rows (p : Coeff21) :
    BothRows (rotate p) ↔ BothRows p := by
  obtain ⟨hr, hs, ha⟩ := rotate_preserves_joint_counts p
  simp only [BothRows, hr, hs, ha]

private theorem both_rows_of_graph_or_fiber (D : DegreeFacts) (L : LocalFlowExistence)
    (lin : HurwitzLinearization) (sard : SardFacts) (bkk : SevenMonomialBound)
    (existence : CenterManifoldExistence) (transfer : CenterManifoldReduction)
    (phase : ScalarPhaseLine) (p : Coeff21) (hrows : AllRowsBothSigns p)
    (h : ConnectedOrExceptional p) : BothRows p := by
  rcases h with ⟨h₀, h₂⟩ | ⟨g, hg⟩
  · exact joint_table_of_physical_count_data D L sard bkk p
      (Or.inr (Or.inr (exceptional_fiber_count_data D L lin bkk p hrows h₀ h₂)))
  · by_cases hnonzero : ∃ z ∈ g.domain, residual g z ≠ 0
    · have hloss (z : ℝ) (hz : z ∈ g.domain) (_ : residual g z = 0) :
          ∀ i, 0 < negativeSum p (g.x z, g.y z, z) i := by
        obtain ⟨hzz, hx, hy⟩ := g.positive_of_mem z hz
        exact negativeSum_pos_of_both_signs p hrows ⟨hx, hy, hzz⟩
      exact joint_table_of_physical_count_data D L sard bkk p
        (Or.inr (Or.inl
          (connected_graph_count_data D L lin sard bkk existence transfer phase
            g hg hnonzero hloss)))
    · have hzero : EqOn (residual g) 0 g.domain :=
        fun z hz => by by_contra hne; exact hnonzero ⟨z, hz, hne⟩
      exact both_rows_of_zero (zero_counts_of_zero_residual D L g hzero)

/-- The physical joint-table exclusions, including the stronger all-regular
row. The connected-or-exceptional dispatch covers every coefficient field.
Each analytic or dynamical input is passed as an explicit classical fact. -/
theorem joint_table (D : DegreeFacts) (L : LocalFlowExistence) (lin : HurwitzLinearization)
    (sard : SardFacts) (bkk : SevenMonomialBound)
    (existence : CenterManifoldExistence) (transfer : CenterManifoldReduction)
    (phase : ScalarPhaseLine) (p : Coeff21) :
    let r := (regularPositiveEquilibria p).encard.toNat
    let s := (positiveAttractors p).encard.toNat
    admitted r s ∧ (AllRegular p → admittedAllRegular r s) := by
  change BothRows p
  by_cases h : AllRowsBothSigns p
  · let fixed := both_rows_of_graph_or_fiber D L lin sard bkk existence transfer phase
    rcases exists_connected_or_exceptional p h with h₀ | h₁ | h₂
    · exact fixed p h h₀
    · exact (rotation_preserves_both_rows p).mp (fixed (rotate p) (bothSigns_rotate p h) h₁)
    · have h₁ := bothSigns_rotate p h
      have h₂' := bothSigns_rotate (rotate p) h₁
      exact (rotation_preserves_both_rows p).mp ((rotation_preserves_both_rows (rotate p)).mp
        (fixed (rotate (rotate p)) h₂' h₂))
  · exact both_rows_of_zero (zero_counts_of_missing_sign_group D L p h)

/-- Both joint-table rows, together with finite bounds on the two counted sets. -/
theorem joint_table_finite (D : DegreeFacts) (L : LocalFlowExistence) (lin : HurwitzLinearization)
    (sard : SardFacts) (bkk : SevenMonomialBound)
    (existence : CenterManifoldExistence) (transfer : CenterManifoldReduction)
    (phase : ScalarPhaseLine) (p : Coeff21) :
    let r := (regularPositiveEquilibria p).encard.toNat
    let s := (positiveAttractors p).encard.toNat
    (regularPositiveEquilibria p).encard ≤ 5 ∧ (positiveAttractors p).encard ≤ 3 ∧
      admitted r s ∧ (AllRegular p → admittedAllRegular r s) := by
  have hs : (positiveAttractors p).encard ≤ 3 :=
    StabilityCeilingUniversal.attractor_encard_le_three D L sard bkk p
  have hr : (regularPositiveEquilibria p).encard ≤ 5 := calc
    _ ≤ (positiveAttractors p).encard + 2 :=
      regular_encard_le_attractor_encard_add_two lin sard bkk p
    _ ≤ (3 : ENat) + 2 := add_le_add hs le_rfl
    _ = 5 := by norm_num
  exact ⟨hr, hs, joint_table D L lin sard bkk existence transfer phase p⟩

end ZeroOneCRNT.StabilityCeilingTableDispatch
