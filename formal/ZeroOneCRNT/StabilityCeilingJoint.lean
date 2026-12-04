module

public import ZeroOneCRNT.StabilityCeilingCounts
public import ZeroOneCRNT.StabilityCeilingDynamics
public import ZeroOneCRNT.StabilityCeilingUniversal

set_option linter.style.header false

/-! Conditional assembly of both joint stability-table exclusions. -/

@[expose] public section

namespace ZeroOneCRNT.StabilityCeilingJoint

open LowMixed Set StabilityCeilingCounts StabilityCeilingDynamics StabilityCeilingFlow
  StabilityCeilingFlowIndex StabilityCeilingGraph StabilityCeilingAlternation

def regularPositiveEquilibria (p : Coeff21) : Set Vec :=
  {u | u ∈ orthant ∧ physicalField p u = 0 ∧ detAt (physicalField p) u ≠ 0}

def positiveAttractors (p : Coeff21) : Set Vec :=
  {u | AsymptoticallyStableIn (physicalField p) orthant u}

def AllRegular (p : Coeff21) : Prop :=
  ∀ u ∈ orthant, physicalField p u = 0 → detAt (physicalField p) u ≠ 0

/-- Numerical data to be obtained from the full ordered list of graph zeros.
Each pair records the residual's left and right signs, including at even-order
zeros. `singular` counts the singular sign-changing zeros. -/
structure GraphCountData (p : Coeff21) (r s : ℕ) where
  signs : List (Bool × Bool)
  singular : ℕ
  adjacent : signs.IsChain (fun a b => a.2 = b.1)
  crossing_count : r + singular = (crossingDirections signs).length
  attractor_count : s = (crossingDirections signs).count true
  multiplicity_cap : r + 3 * singular ≤ 5
  upward_regular_cap : (crossingDirections signs).count false ≤ 2 + singular
  all_regular : AllRegular p → singular = 0

/-- Counts from the two exceptional fibers, using zero counts for an absent
fiber. The split case requires one determinant of each sign. -/
structure FiberCountData (r s : ℕ) where
  down₁ : ℕ
  down₂ : ℕ
  up₁ : ℕ
  up₂ : ℕ
  regular_count : r = down₁ + down₂ + up₁ + up₂
  attractor_count : s = down₁ + down₂
  down₁_cap : down₁ ≤ 1
  down₂_cap : down₂ ≤ 1
  up₁_cap : up₁ ≤ 1
  up₂_cap : up₂ ≤ 1
  split_signs : down₁ + up₁ = 1 → down₂ + up₂ = 1 → down₁ + down₂ = 1

private theorem bool_counts_add_length (l : List Bool) :
    l.count true + l.count false = l.length := by
  induction l with
  | nil => rfl
  | cons b bs ih => cases b <;> simp <;> omega

/-- Both table exclusions follow once the complete graph or fiber data are
identified with the physical equilibrium and attractor counts. The graph
and fiber data are explicit premises of this theorem. -/
theorem joint_table_of_count_data (p : Coeff21) {r s : ℕ}
    (hr : (regularPositiveEquilibria p).encard = r)
    (hs : (positiveAttractors p).encard = s)
    (counts : r = 0 ∧ s = 0 ∨ Nonempty (GraphCountData p r s) ∨ Nonempty (FiberCountData r s)) :
    admitted (regularPositiveEquilibria p).encard.toNat (positiveAttractors p).encard.toNat ∧
      (AllRegular p → admittedAllRegular
        (regularPositiveEquilibria p).encard.toNat (positiveAttractors p).encard.toNat) := by
  rw [hr, hs, ENat.toNat_natCast, ENat.toNat_natCast]
  rcases counts with hzero | hgraph | hfibers
  · obtain ⟨rfl, rfl⟩ := hzero
    exact ⟨by simp [admitted], fun _ => by simp [admittedAllRegular]⟩
  · obtain ⟨g⟩ := hgraph
    have hb := alternating_count_balance _ (crossingDirections_alternate _ g.adjacent)
    have hcount := g.crossing_count.trans (bool_counts_add_length _).symm
    rw [← g.attractor_count] at hcount hb
    obtain ⟨ha, har⟩ := graph_counts_in_table hcount g.multiplicity_cap hb.1 hb.2
      g.upward_regular_cap
    exact ⟨ha, fun h => har (g.all_regular h)⟩
  · obtain ⟨f⟩ := hfibers
    have h := exceptional_counts_in_all_regular_table f.down₁_cap f.down₂_cap f.up₁_cap f.up₂_cap
      f.split_signs
    rw [← f.regular_count, ← f.attractor_count] at h
    exact ⟨admitted_of_all_regular h, fun _ => h⟩

/-- Both rows for the physical counts. Only the graph-or-fiber count
identification remains as a manuscript premise. -/
theorem joint_table_of_physical_count_data (D : DegreeFacts) (L : LocalFlowExistence)
    (sard : SardFacts) (bkk : SevenMonomialBound) (p : Coeff21)
    (counts : let r := (regularPositiveEquilibria p).encard.toNat
              let s := (positiveAttractors p).encard.toNat
              r = 0 ∧ s = 0 ∨ Nonempty (GraphCountData p r s) ∨ Nonempty (FiberCountData r s)) :
    admitted (regularPositiveEquilibria p).encard.toNat (positiveAttractors p).encard.toNat ∧
      (AllRegular p → admittedAllRegular
        (regularPositiveEquilibria p).encard.toNat (positiveAttractors p).encard.toNat) := by
  have hbound := bkk (signed p) (physicalField p) (fun u i => by
    rw [physicalField, f21, coord_fromCoords])
  have hsub : regularPositiveEquilibria p ⊆
      {u | physicalField p u = 0 ∧ Torus u ∧ detAt (physicalField p) u ≠ 0} :=
    fun _ hu => ⟨hu.2.1, fun i => (hu.1 i).ne', hu.2.2⟩
  have hr := (Set.encard_le_encard hsub).trans hbound
  have hs := StabilityCeilingUniversal.attractor_encard_le_three D L sard bkk p
  refine joint_table_of_count_data p ?_ ?_ counts
  · exact (ENat.natCast_toNat_eq_self.mpr (ne_top_of_le_ne_top (by simp) hr)).symm
  · exact (ENat.natCast_toNat_eq_self.mpr (ne_top_of_le_ne_top (by simp) hs)).symm

private theorem regular_state_of_mem (p : Coeff21) {u : Vec}
    (hu : u ∈ regularPositiveEquilibria p) : IsNondegeneratePosSS21 p (fromCoords u) := by
  refine ⟨⟨(positive_iff_coord _).mpr (fun i => by simpa only [coord_fromCoords] using hu.1 i),
    ?_⟩, ?_⟩
  · have hzero : fromCoords (0 : Vec) = (0, 0, 0) := rfl
    simpa only [physicalField, fromCoords_coord, hzero] using congrArg fromCoords hu.2.1
  · rw [← physicalField_detAt]
    exact hu.2.2

/-- At most two regular equilibria can be nonattractors. In particular,
this excludes the pairs `(3,0)` and `(5,2)` even with singular equilibria. -/
theorem regular_encard_le_attractor_encard_add_two (lin : HurwitzLinearization)
    (sard : SardFacts) (bkk : SevenMonomialBound) (p : Coeff21) :
    (regularPositiveEquilibria p).encard ≤ (positiveAttractors p).encard + 2 := by
  let R := {u | u ∈ orthant ∧ physicalField p u = 0 ∧ 0 < detAt (physicalField p) u}
  have hsub : regularPositiveEquilibria p ⊆ positiveAttractors p ∪ R := by
    intro u hu
    rcases lt_or_gt_of_ne hu.2.2 with hn | hp
    · left
      change AsymptoticallyStableIn (physicalField p) orthant u
      have he : coord (fromCoords u) = u := funext (coord_fromCoords u)
      rw [physicalField_detAt] at hn
      simpa only [he] using attractor_of_det_neg lin p _ (regular_state_of_mem p hu).1 hn
    · exact Or.inr ⟨hu.1, hu.2.1, hp⟩
  exact (Set.encard_le_encard hsub).trans (Set.encard_union_le _ _ |>.trans
    (add_le_add le_rfl (StabilityCeilingUniversal.positive_det_encard_le_two sard bkk p)))

/-- The all-regular row for a field whose first two equations already give a
connected positive graph. The proof derives all counts from the physical sets. -/
theorem joint_table_of_regular_connected_graph (D : DegreeFacts) (L : LocalFlowExistence)
    (lin : HurwitzLinearization) (sard : SardFacts) (bkk : SevenMonomialBound)
    (p : Coeff21) (g : PositiveGraph p) (hgraph : OrdConnected g.domain) (hreg : AllRegular p) :
    admittedAllRegular
      (regularPositiveEquilibria p).encard.toNat (positiveAttractors p).encard.toNat := by
  obtain ⟨directions, hchain, hN, hall, hneg, hpos⟩ :=
    regular_graph_crossing_counts bkk p g hgraph hreg
  have hr : regularPositiveEquilibria p = {u | u ∈ orthant ∧ physicalField p u = 0} := by
    ext u
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hreg u h.1 h.2⟩⟩
  have hclass (u : Vec) (hu : u ∈ orthant) (hz : physicalField p u = 0) :
      AsymptoticallyStableIn (physicalField p) orthant u ↔ detAt (physicalField p) u < 0 := by
    have hstate := regular_state_of_mem p ⟨hu, hz, hreg u hu hz⟩
    rw [physicalField_detAt]
    have he : coord (fromCoords u) = u := funext (coord_fromCoords u)
    simpa only [he] using regular_attractor_iff_det_neg D L lin p _ hstate
  have hs : positiveAttractors p =
      {u | u ∈ orthant ∧ physicalField p u = 0 ∧ detAt (physicalField p) u < 0} := by
    ext u
    constructor
    · intro h
      exact ⟨h.1, h.2.1, (hclass u h.1 h.2.1).mp h⟩
    · intro h
      exact (hclass u h.1 h.2.1).mpr h.2.2
  have hup : directions.count false ≤ 2 := by
    have h := StabilityCeilingUniversal.positive_det_encard_le_two sard bkk p
    rw [hpos] at h
    exact_mod_cast h
  rw [hr, hs, hall, hneg, ENat.toNat_natCast, ENat.toNat_natCast]
  obtain ⟨hd, hu⟩ := alternating_count_balance directions hchain
  exact (graph_counts_in_table (singular := 0) (by simpa using (bool_counts_add_length _).symm)
    (by simpa using hN) hd hu (by simpa using hup)).2 rfl

end ZeroOneCRNT.StabilityCeilingJoint
