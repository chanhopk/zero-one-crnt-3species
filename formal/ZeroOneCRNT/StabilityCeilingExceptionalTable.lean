module

public import ZeroOneCRNT.StabilityCeilingExceptional
public import ZeroOneCRNT.StabilityCeilingJoint

set_option linter.style.header false

/-! The physical counts for the exceptional branch of the joint table. -/

@[expose] public section

namespace ZeroOneCRNT.StabilityCeilingExceptionalTable

open Set LowMixed StabilityCeilingDynamics StabilityCeilingFlow StabilityCeilingFlowIndex
  StabilityCeilingFiber StabilityCeilingExceptional StabilityCeilingConnectivity
  StabilityCeilingJoint

private theorem to_state (p : Coeff21) {x : Vec} (h : x ∈ regularPositiveEquilibria p) :
    IsNondegeneratePosSS21 p (fromCoords x) := by
  refine ⟨⟨(positive_iff_coord _).mpr (fun i => by simpa only [coord_fromCoords] using h.1 i),
    ?_⟩, ?_⟩
  · have he : fromCoords (0 : Vec) = (0, 0, 0) := rfl
    simpa only [physicalField, fromCoords_coord, he] using congrArg fromCoords h.2.1
  · rw [← physicalField_detAt]
    exact h.2.2

private theorem from_state (p : Coeff21) {x : State} (h : IsNondegeneratePosSS21 p x) :
    coord x ∈ regularPositiveEquilibria p := by
  refine ⟨(positive_iff_coord _).mp h.1.1, ?_, ?_⟩
  · rw [physicalField, fromCoords_coord, h.1.2]
    funext i
    fin_cases i <;> rfl
  · simpa only [physicalField_detAt, fromCoords_coord] using h.2

private theorem signs_differ_of_mul_neg {a b : ℝ} (h : a * b < 0) :
    decide (a < 0) ≠ decide (b < 0) := by
  rcases mul_neg_iff.mp h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · simp [not_lt_of_ge ha.le, hb]
  · simp [ha, not_lt_of_ge hb.le]

/-- Derive the exceptional-fiber count data from the physical regular
equilibria and attractors. The two buckets record the two possible
vertical coordinates, with an empty bucket when fewer fibers occur. -/
theorem exceptional_fiber_count_data (D : DegreeFacts) (L : LocalFlowExistence)
    (lin : HurwitzLinearization) (bkk : SevenMonomialBound) (p : Coeff21)
    (hrows : AllRowsBothSigns p)
    (h₀ : (K0 ∘ ofCoeff21 p) = 0) (h₂ : (K2 ∘ ofCoeff21 p) = 0) :
    Nonempty (FiberCountData (regularPositiveEquilibria p).encard.toNat
      (positiveAttractors p).encard.toNat) := by
  classical
  let d := detAt (physicalField p)
  let Rp := regularPositiveEquilibria p
  have hbound := bkk (signed p) (physicalField p) (fun u i => by
    rw [physicalField, f21, coord_fromCoords])
  have hsub : Rp ⊆ {u | physicalField p u = 0 ∧ Torus u ∧ d u ≠ 0} :=
    fun _ hu => ⟨hu.2.1, fun i => (hu.1 i).ne', hu.2.2⟩
  have hfin : Rp.Finite := Set.finite_of_encard_le_coe ((Set.encard_le_encard hsub).trans hbound)
  let R := hfin.toFinset
  have hR (u : Vec) : u ∈ R ↔ u ∈ Rp := hfin.mem_toFinset
  let z := fun u : Vec => u 2
  let T := R.image z
  let H' := deriv (H ∘ ofCoeff21 p)
  have hstate (u : Vec) (hu : u ∈ R) : IsNondegeneratePosSS21 p (u 0, u 1, z u) :=
    to_state p ((hR u).mp hu)
  have hvert (w : ℝ) (hw : w ∈ T) : H (ofCoeff21 p w) = 0 ∧ H' w ≠ 0 := by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
    exact (exceptional_regular_vertical_root hrows h₀ h₂ (hstate u hu)).imp_right And.left
  have hT : T.card ≤ 2 := by
    have ht : T.card ≤ (Finset.univ : Finset Bool).card := by
      apply Finset.card_le_card_of_injOn (fun z => decide (H' z < 0))
      · exact fun _ _ => Finset.mem_univ _
      · intro a ha b hb he
        by_contra hn
        exact signs_differ_of_mul_neg (exceptional_simple_vertical_slopes_opposite hn
          (hvert a ha).1 (hvert b hb).1 (hvert a ha).2 (hvert b hb).2) he
    simpa using ht
  obtain ⟨z₁, hz₁⟩ : ∃ z₁ : ℝ, T.Nonempty → z₁ ∈ T := by
    by_cases e : T.Nonempty
    · exact ⟨e.choose, fun _ => e.choose_spec⟩
    · exact ⟨0, fun ht => (e ht).elim⟩
  let F₁ := R.filter fun x => z x = z₁
  let F₂ := R.filter fun x => z x ≠ z₁
  have hF₁ : F₁ ⊆ R := Finset.filter_subset _ _
  have hF₂ : F₂ ⊆ R := Finset.filter_subset _ _
  have hzF₂ (u v : Vec) (hu : u ∈ F₂) (hv : v ∈ F₂) : z u = z v := by
    by_contra hn
    have hzu : z u ∈ T := Finset.mem_image_of_mem _ (hF₂ hu)
    have hzv : z v ∈ T := Finset.mem_image_of_mem _ (hF₂ hv)
    have hz₁' := hz₁ ⟨z u, hzu⟩
    have hu' : z u ≠ z₁ := (Finset.mem_filter.mp hu).2
    have hv' : z v ≠ z₁ := (Finset.mem_filter.mp hv).2
    have ht : ({z₁, z u, z v} : Finset ℝ) ⊆ T := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> assumption
    have hcard : ({z₁, z u, z v} : Finset ℝ).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [Ne.symm hu', Ne.symm hv']),
        Finset.card_insert_of_notMem (by simp [hn]), Finset.card_singleton]
    have := Finset.card_le_card ht
    omega
  let neg := fun (F : Finset Vec) => F.filter fun x => d x < 0
  let pos := fun (F : Finset Vec) => F.filter fun x => 0 < d x
  have hopp (u v : Vec) (hu : u ∈ R) (hv : v ∈ R) (hzu : z u = z v) (hne : u ≠ v) :
      d u * d v < 0 := by
    have hus := hstate u hu
    have hvs := hstate v hv
    have hy : u 1 ≠ v 1 := by
      intro he
      have hx₁ := (exceptional_regular_vertical_root hrows h₀ h₂ hus).2.2
      have hx₂ := (exceptional_regular_vertical_root hrows h₀ h₂ hvs).2.2
      rw [he, hzu] at hx₁
      have hx := hx₁.trans hx₂.symm
      exact hne (funext fun i => by
        fin_cases i
        · exact hx
        · exact he
        · exact hzu)
    change detAt (physicalField p) u * detAt (physicalField p) v < 0
    rw [physicalField_detAt, physicalField_detAt]
    change detJ21 p (u 0, u 1, z u) * detJ21 p (v 0, v 1, z v) < 0
    rw [← hzu] at hvs ⊢
    exact same_regular_fiber_determinants_opposite hrows h₀ h₂ hy hus hvs
  have hsignCaps (F : Finset Vec) (hF : F ⊆ R)
      (hfiber : ∀ u v, u ∈ F → v ∈ F → z u = z v) : (neg F).card ≤ 1 ∧ (pos F).card ≤ 1 := by
    constructor <;> apply Finset.card_le_one_iff.mpr
    · intro u v hu hv
      obtain ⟨huF, hdu⟩ := Finset.mem_filter.mp hu
      obtain ⟨hvF, hdv⟩ := Finset.mem_filter.mp hv
      by_contra hn
      exact (not_lt_of_ge (mul_pos_of_neg_of_neg hdu hdv).le)
        (hopp u v (hF huF) (hF hvF) (hfiber u v huF hvF) hn)
    · intro u v hu hv
      obtain ⟨huF, hdu⟩ := Finset.mem_filter.mp hu
      obtain ⟨hvF, hdv⟩ := Finset.mem_filter.mp hv
      by_contra hn
      exact (not_lt_of_ge (mul_pos hdu hdv).le)
        (hopp u v (hF huF) (hF hvF) (hfiber u v huF hvF) hn)
  have hpart (F : Finset Vec) (hF : F ⊆ R) : (neg F).card + (pos F).card = F.card := by
    have he : (F.filter fun u => ¬d u < 0) = pos F := by
      apply Finset.filter_congr
      intro u hu
      have hn := ((hR _).mp (hF hu)).2.2
      exact not_lt.trans (lt_iff_le_and_ne.trans (and_iff_left hn.symm)).symm
    have := Finset.card_filter_add_card_filter_not (s := F) (fun u => d u < 0)
    rwa [he] at this
  have hsz₁ (u v : Vec) (hu : u ∈ F₁) (hv : v ∈ F₁) : z u = z v :=
    (Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm
  obtain ⟨hd₁, hu₁⟩ := hsignCaps F₁ hF₁ hsz₁
  obtain ⟨hd₂, hu₂⟩ := hsignCaps F₂ hF₂ hzF₂
  have hr : Rp.encard.toNat = R.card := by rw [hfin.encard_eq_coe_toFinset_card, ENat.toNat_natCast]
  have hnegSet : positiveAttractors p = (↑(neg R) : Set Vec) := by
    ext w
    constructor
    · intro hst
      have hdw := exceptional_attractor_regular_of_rows D L p w hrows h₀ h₂ hst
      have hw : w ∈ Rp := ⟨hst.1, hst.2.1, hdw⟩
      have he : coord (fromCoords w) = w := funext (coord_fromCoords w)
      have hh := regular_attractor_iff_det_neg D L lin p _ (to_state p hw)
      rw [he, ← physicalField_detAt] at hh
      exact Finset.mem_filter.mpr ⟨(hR w).mpr hw, hh.mp hst⟩
    · intro hw
      obtain ⟨hwR, hwneg⟩ := Finset.mem_filter.mp hw
      have he : coord (fromCoords w) = w := funext (coord_fromCoords w)
      have hh := regular_attractor_iff_det_neg D L lin p _ (to_state p ((hR w).mp hwR))
      rw [he, ← physicalField_detAt] at hh
      exact hh.mpr hwneg
  have hs : (positiveAttractors p).encard.toNat = (neg R).card := by
    rw [hnegSet, Set.encard_coe_eq_coe_finsetCard, ENat.toNat_natCast]
  have hRcount : F₁.card + F₂.card = R.card :=
    Finset.card_filter_add_card_filter_not (fun x => z x = z₁)
  have hScount : (neg F₁).card + (neg F₂).card = (neg R).card := by
    have he (P : Vec → Prop) [DecidablePred P] :
        neg (R.filter P) = (neg R).filter P := by
      ext x
      simp [neg, and_comm, and_left_comm]
    rw [show neg F₁ = (neg R).filter _ from he _, show neg F₂ = (neg R).filter _ from he _]
    exact Finset.card_filter_add_card_filter_not (fun x => z x = z₁)
  refine ⟨⟨(neg F₁).card, (neg F₂).card, (pos F₁).card, (pos F₂).card, ?_,
    hs.trans hScount.symm, hd₁, hd₂, hu₁, hu₂, ?_⟩⟩
  · have h₁ := hpart F₁ hF₁
    have h₂ := hpart F₂ hF₂
    change Rp.encard.toNat = _
    rw [hr]
    omega
  intro h₁ h₂'
  obtain ⟨u₁, hu₁F⟩ := Finset.card_eq_one.mp ((hpart F₁ hF₁).symm.trans h₁)
  obtain ⟨u₂, hu₂F⟩ := Finset.card_eq_one.mp ((hpart F₂ hF₂).symm.trans h₂')
  have hu₁ : u₁ ∈ F₁ := by rw [hu₁F]; exact Finset.mem_singleton_self _
  have hu₂ : u₂ ∈ F₂ := by rw [hu₂F]; exact Finset.mem_singleton_self _
  have hz₁F := (Finset.mem_filter.mp hu₁).2
  have hz₂F := (Finset.mem_filter.mp hu₂).2
  have hz12 : z u₁ ≠ z u₂ := fun he => hz₂F (he.symm.trans hz₁F)
  have hu₁S := hstate u₁ (hF₁ hu₁)
  have hu₂S := hstate u₂ (hF₂ hu₂)
  have huniq (F : Finset Vec) (u : Vec) (huF : F = {u})
      (hm : ∀ v ∈ R, z v = z u → v ∈ F) (w : ℝ)
      (hw : IsNondegeneratePosSS21 p (solveX p w (z u), w, z u)) : w = u 1 := by
    let v := coord (solveX p w (z u), w, z u)
    have hv : v ∈ F := hm _ ((hR _).mpr (from_state p hw)) rfl
    rw [huF, Finset.mem_singleton] at hv
    exact congrFun hv 1
  have hu₁U : ∀ w, 0 < w → IsNondegeneratePosSS21 p (solveX p w (z u₁), w, z u₁) → w = u₁ 1 :=
    fun w _ => huniq F₁ u₁ hu₁F (fun v hv he => Finset.mem_filter.mpr ⟨hv, he.trans hz₁F⟩) w
  have hu₂U : ∀ w, 0 < w → IsNondegeneratePosSS21 p (solveX p w (z u₂), w, z u₂) → w = u₂ 1 :=
    fun w _ => huniq F₂ u₂ hu₂F (fun v hv he =>
      Finset.mem_filter.mpr ⟨hv, fun hz => hz₂F (he.symm.trans hz)⟩) w
  have hdet : d u₁ * d u₂ < 0 := by
    change detAt (physicalField p) u₁ * detAt (physicalField p) u₂ < 0
    rw [physicalField_detAt, physicalField_detAt]
    rcases lt_or_gt_of_ne hz12 with hlt | hgt
    · exact split_regular_fiber_determinants_opposite hrows h₀ h₂ hlt hu₁S hu₂S hu₁U hu₂U
    · rw [mul_comm]
      exact split_regular_fiber_determinants_opposite hrows h₀ h₂ hgt hu₂S hu₁S hu₂U hu₁U
  rw [hu₁F, hu₂F]
  rcases mul_neg_iff.mp hdet with ⟨hdu₁, hdu₂⟩ | ⟨hdu₁, hdu₂⟩
  · simp [neg, Finset.filter_singleton, not_lt_of_ge hdu₁.le, hdu₂]
  · simp [neg, Finset.filter_singleton, hdu₁, not_lt_of_ge hdu₂.le]

end ZeroOneCRNT.StabilityCeilingExceptionalTable
