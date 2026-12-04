module

public import ZeroOneCRNT.StabilityCeilingPersistence
public import ZeroOneCRNT.LowMixed

set_option linter.style.header false

/-! The stability cap for at most one active cross-production term. -/

@[expose] public section

namespace ZeroOneCRNT.StabilityCeilingLowMixed

open Filter Set LowMixed StabilityCeilingDynamics StabilityCeilingFlow StabilityCeilingPersistence
open scoped Topology

/-- Filling and regularizing keeps the only permitted cross-production
coefficient fixed, and each chosen attractor persists with negative index. -/
theorem lowMixed_attractor_count_le_two (D : DegreeFacts) (L : LocalFlowExistence)
    (sard : SardFacts) (bkk : SevenMonomialBound) (c : Coeff) (hc : Nonnegative c)
    (s : Finset Vec) (hs : ∀ u ∈ s, AsymptoticallyStableIn (field c) orthant u) : s.card ≤ 2 := by
  classical
  let F := fun q : (ℝ × Vec) × Vec => field (fill c q.1.1 q.1.2) q.2
  have hF : ContDiff ℝ ⊤ F := field_fill_smooth c
  have hF0 : (fun u => F (0, u)) = field c := by
    unfold F
    simp only [Prod.fst_zero, Prod.snd_zero, fill_zero]
  have hbase : ContDiff ℝ 1 (fun u => F (0, u)) := by
    rw [hF0]
    exact (field_smooth c).of_le le_top
  have hstay := eventually_persist_attractors D L orthant_open F hF.continuous 0 hbase s
    (by simpa only [hF0] using hs)
  obtain ⟨ε, b, hUb, hstrict, hreg⟩ := exists_regular_fill sard c hc hstay
  let c' := fill c ε b
  have hcount := count_regular D bkk c' hstrict hreg
  have hfin : {u | u ∈ orthant ∧ field c' u = 0}.Finite :=
    Set.finite_of_encard_le_coe hcount.1
  obtain ⟨ψ, hinj, hψ⟩ := hUb ((field_smooth c').of_le le_top)
    (fun u _ hz => (hreg u hz).2) hfin
  let R := Finset.univ.image ψ
  have hsub : (R : Set Vec) ⊆ {u | LowMixed.Positive u ∧ field c' u = 0 ∧
      detAt (field c') u < 0} := by
    intro u hu
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    exact hψ i
  have hcard : R.card = s.card := by simp [R, Finset.card_image_of_injective _ hinj]
  have hle := (Set.encard_le_encard hsub).trans hcount.2
  rw [Set.encard_coe_eq_coe_finsetCard, hcard] at hle
  exact_mod_cast hle

theorem canonical_attractor_count_le_two (D : DegreeFacts) (L : LocalFlowExistence)
    (sard : SardFacts) (bkk : SevenMonomialBound) (p : Coeff21)
    (h₀ : row p 0 3 = 0) (h₁ : row p 1 3 = 0)
    (s : Finset Vec) (hs : ∀ u ∈ s, AsymptoticallyStableIn (physicalField p) orthant u) :
    s.card ≤ 2 := by
  have he : field (coeff21ToLowMixed p) = physicalField p :=
    funext fun u => funext (field_alignment p h₀ h₁ u)
  exact lowMixed_attractor_count_le_two D L sard bkk _ (coeff21ToLowMixed_nonnegative p) s
    (by simpa only [he] using hs)

/-- The coordinate isometry induced by a permutation of the species. -/
def reindex (σ : Equiv.Perm Species) : Vec ≃ᵢ Vec :=
  IsometryEquiv.piCongrLeft' (Y := fun _ => ℝ) σ

/-- Relabeling reads each new coordinate from the corresponding old coordinate. -/
theorem reindex_apply (σ : Equiv.Perm Species) (u : Vec) (i : Species) :
    reindex σ u i = u (σ.symm i) := rfl

/-- Transport of local asymptotic stability by species relabeling, with time
and the positive state domain preserved. -/
theorem stable_reindex (σ : Equiv.Perm Species) {F G : Vec → Vec}
    (he : ∀ u, G (reindex σ u) = reindex σ (F u)) {p : Vec}
    (hp : AsymptoticallyStableIn F orthant p) :
    AsymptoticallyStableIn G orthant (reindex σ p) := by
  let T := reindex σ
  have hmap (u : Vec) (hu : u ∈ orthant) : T u ∈ orthant := fun i => hu (σ.symm i)
  have hzero : G (T p) = 0 := by rw [he p, hp.2.1]; rfl
  have hforward {u : Vec} {γ : ℝ → Vec} (hγ : ForwardSolution F orthant u γ) :
      ForwardSolution G orthant (T u) (T ∘ γ) := by
    refine ⟨congrArg T hγ.1, fun t ht => hmap (γ t) (hγ.2.1 ht), ?_⟩
    intro t ht
    change HasDerivWithinAt (T ∘ γ) (G (T (γ t))) (Ici 0) t
    rw [he]
    apply hasDerivWithinAt_pi.mpr
    intro i
    exact (hasDerivWithinAt_pi.mp (hγ.2.2 t ht)) (σ.symm i)
  have hunmap {δ : ℝ} {u : Vec} (hu : u ∈ Metric.ball (T p) δ) :
      T.symm u ∈ Metric.ball p δ := by
    change dist (T.symm u) p < δ
    rw [← T.symm_apply_apply p, T.symm.isometry.dist_eq]
    exact hu
  have hball {ε : ℝ} {u : Vec} (hu : u ∈ Metric.ball p ε) :
      T u ∈ Metric.ball (T p) ε := by
    change dist (T u) (T p) < ε
    rw [T.isometry.dist_eq]
    exact hu
  refine ⟨hmap p hp.1, hzero, ?_, ?_⟩
  · intro ε hε
    obtain ⟨δ, hδ, hδsol⟩ := hp.2.2.1 ε hε
    refine ⟨δ, hδ, fun u hu => ?_⟩
    obtain ⟨γ, hγ, hγball⟩ := hδsol (T.symm u) (hunmap hu)
    exact ⟨T ∘ γ, by simpa only [T.apply_symm_apply] using hforward hγ,
      fun t ht => hball (hγball ht)⟩
  · obtain ⟨δ, hδ, hδsol⟩ := hp.2.2.2
    refine ⟨δ, hδ, fun u hu => ?_⟩
    obtain ⟨γ, hγ, hlim⟩ := hδsol (T.symm u) (hunmap hu)
    exact ⟨T ∘ γ, by simpa only [T.apply_symm_apply] using hforward hγ,
      T.continuous.continuousAt.tendsto.comp hlim⟩

private theorem physicalField_relabel (σ : Equiv.Perm Species) (κ : StdReaction → ℝ)
    (hκ : ∀ e, 0 ≤ κ e) (u : Vec) :
    physicalField (coeffOfRates (relabelRates σ κ) (fun _ => hκ _)) (reindex σ u) =
      reindex σ (physicalField (coeffOfRates κ hκ) u) := by
  have he : fromCoords (reindex σ u) = relabelState σ (fromCoords u) := by
    apply state_ext
    intro i
    simp [reindex_apply]
  have hκ' : ∀ e, 0 ≤ relabelRates σ κ e := fun _ => hκ _
  have hfield := (coeffOfRates_agrees (relabelRates σ κ) hκ').1
  have hfield₀ := (coeffOfRates_agrees κ hκ).1
  funext i
  rw [reindex_apply, physicalField, physicalField, hfield, hfield₀, he, relabel_f,
    relabelState_coord]

/-- The low-mixed stability ceiling in physical mass-action coordinates.
The count includes singular attractors, and the cross term may be in any row. -/
theorem at_most_two_attractors_at_most_one_cross (D : DegreeFacts) (L : LocalFlowExistence)
    (sard : SardFacts) (bkk : SevenMonomialBound) (κ : StdReaction → ℝ)
    (hκ : ∀ e, 0 ≤ κ e) (hcross : AtMostOneCross (coeffOfRates κ hκ)) (s : Finset Vec)
    (hs : ∀ u ∈ s, AsymptoticallyStableIn (physicalField (coeffOfRates κ hκ)) orthant u) :
    s.card ≤ 2 := by
  classical
  have hchoose : ∃ σ : Equiv.Perm Species, ∀ j, j ≠ 2 →
      row (coeffOfRates (relabelRates σ κ) (fun _ => hκ _)) j 3 = 0 := by
    by_cases ha : ∃ i, 0 < row (coeffOfRates κ hκ) i 3
    · obtain ⟨i, hi⟩ := ha
      let σ := Equiv.swap i (2 : Species)
      refine ⟨σ, fun j hj => ?_⟩
      have hrel := cross_relabel σ κ hκ (σ.symm j)
      rw [σ.apply_symm_apply] at hrel
      rw [hrel]
      refine le_antisymm (le_of_not_gt fun h => hj ?_) ((coeffOfRates κ hκ).nonneg _ _)
      have hsame := hcross _ _ h hi
      simpa [σ] using congrArg σ hsame
    · let σ := Equiv.refl Species
      refine ⟨σ, fun j _ => ?_⟩
      rw [show j = σ j from rfl, cross_relabel]
      exact le_antisymm (le_of_not_gt fun h => ha ⟨j, h⟩) ((coeffOfRates κ hκ).nonneg _ _)
  obtain ⟨σ, hσ⟩ := hchoose
  let p := coeffOfRates (relabelRates σ κ) (fun _ => hκ _)
  let T := reindex σ
  let S := s.image T
  have hstable : ∀ u ∈ S, AsymptoticallyStableIn (physicalField p) orthant u := by
    intro u hu
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    exact stable_reindex σ (physicalField_relabel σ κ hκ) (hs v hv)
  have hcap := canonical_attractor_count_le_two D L sard bkk p (hσ 0 (by decide))
    (hσ 1 (by decide)) S hstable
  simpa [S, Finset.card_image_of_injective _ T.injective] using hcap

end ZeroOneCRNT.StabilityCeilingLowMixed
