module

public import ZeroOneCRNT.SourceRateNormalization
import Mathlib.Data.Fintype.BigOperators

set_option linter.style.header false

/-!
# Coverage of the seven-reaction, seven-source catalog

Networks in this class have one reaction per source. The catalog indexes those
networks by selecting a distinct product complex for each reactant complex.
-/

@[expose] public section

namespace ZeroOneCRNT

open scoped BigOperators

/-- Products permitted at a source in the unrestricted universe. -/
abbrev SourceProduct (s : Reactant) := {p : Complex // reactantComplex s ≠ p}

theorem sourceProduct_card (s : Reactant) : Fintype.card (SourceProduct s) = 7 := by
  revert s
  decide

/-- A labeled catalog entry specifies the product of the reaction at each source. -/
abbrev SevenSourceCatalog := (s : Reactant) → SourceProduct s

def SevenSourceCatalog.reaction (c : SevenSourceCatalog) (s : Reactant) : StdReaction :=
  ⟨(s, (c s).val), (c s).property⟩

theorem SevenSourceCatalog.source_indexed (c : SevenSourceCatalog) :
    IsSourceIndexed c.reaction := fun _ => rfl

/-- The catalog is in bijection with the source-indexed reaction lists. -/
def sevenSourceCatalogEquiv : SevenSourceCatalog ≃
    {ρ : Reactant → StdReaction // IsSourceIndexed ρ} where
  toFun c := ⟨c.reaction, c.source_indexed⟩
  invFun ρ s := ⟨(ρ.val s).val.2, fun h =>
    (ρ.val s).property ((congrArg reactantComplex (ρ.property s)).trans h)⟩
  left_inv c := by
    funext s
    rfl
  right_inv ρ := by
    apply Subtype.ext
    funext s
    apply Subtype.ext
    exact Prod.ext (ρ.property s).symm rfl

theorem sevenSourceCatalog_card : Fintype.card SevenSourceCatalog = 823543 := by
  simp [SevenSourceCatalog, Fintype.card_pi]

/-- Products permitted at a source when product molecularity is at most two. -/
abbrev RestrictedSourceProduct (s : Reactant) :=
  {p : Complex // reactantComplex s ≠ p ∧ molecularity p ≤ 2}

theorem restrictedSourceProduct_card (s : Reactant) :
    Fintype.card (RestrictedSourceProduct s) = 6 := by
  revert s
  decide

abbrev RestrictedSevenSourceCatalog := (s : Reactant) → RestrictedSourceProduct s

def RestrictedSevenSourceCatalog.toCatalog (c : RestrictedSevenSourceCatalog) :
    SevenSourceCatalog := fun s => ⟨(c s).val, (c s).property.1⟩

theorem restrictedSevenSourceCatalog_card : Fintype.card RestrictedSevenSourceCatalog = 279936 := by
  simp [RestrictedSevenSourceCatalog, Fintype.card_pi, restrictedSourceProduct_card]

theorem sourceIndexed_liftRates_self {ρ : Reactant → StdReaction} (hρ : IsSourceIndexed ρ)
    (κ : Reactant → ℝ) (s : Reactant) : liftRates ρ κ (ρ s) = κ s := by
  classical
  rw [liftRates, Finset.sum_eq_single s]
  · simp
  · intro t _ hts
    have hne : ρ s ≠ ρ t := fun h => hts ((hρ t).symm.trans
      ((congrArg (fun e : StdReaction => e.val.1) h).symm.trans (hρ s)))
    simp [hne]
  · simp

/-- Reactions whose rates are nonzero, in the standard reaction universe. -/
noncomputable def activeReactions (κ : StdReaction → ℝ) : Finset StdReaction :=
  open Classical in Finset.univ.filter fun e => κ e ≠ 0

/-- With all seven sources present and at most seven active reactions, every
source has one reaction. The recovered rate assignment is the original one. -/
theorem sevenSourceCatalog_covers {κ : StdReaction → ℝ}
    (hcount : (activeReactions κ).card ≤ 7)
    (hfull : ∀ s : Reactant, ∃ e : StdReaction, e.val.1 = s ∧ 0 < κ e) :
    ∃ c : SevenSourceCatalog, ∃ k : Reactant → ℝ,
      (∀ s, 0 < k s) ∧ liftRates c.reaction k = κ := by
  classical
  choose ρ hρ hpos using hfull
  have hinj : Function.Injective ρ := by
    intro s t h
    exact (hρ s).symm.trans ((congrArg (fun e : StdReaction => e.val.1) h).trans (hρ t))
  let selected := Finset.univ.image ρ
  have hselected : selected ⊆ activeReactions κ := by
    intro e he
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp he
    simp [activeReactions, (hpos s).ne']
  have hcard : selected.card = 7 := by
    simp [selected, Finset.card_image_of_injective _ hinj]
  have hactive : selected = activeReactions κ :=
    Finset.eq_of_subset_of_card_le hselected (hcard.symm ▸ hcount)
  let c := sevenSourceCatalogEquiv.symm ⟨ρ, hρ⟩
  have hreaction : c.reaction = ρ := congrArg Subtype.val
    (sevenSourceCatalogEquiv.apply_symm_apply ⟨ρ, hρ⟩)
  refine ⟨c, κ ∘ ρ, hpos, ?_⟩
  rw [hreaction]
  funext e
  by_cases he : e ∈ selected
  · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp he
    exact sourceIndexed_liftRates_self hρ _ s
  · have hzero : κ e = 0 := by simpa [hactive, activeReactions] using he
    rw [liftRates, hzero]
    apply Finset.sum_eq_zero
    intro s _
    have hne : e ≠ ρ s := fun h => he (Finset.mem_image.mpr ⟨s, Finset.mem_univ _, h.symm⟩)
    simp [hne]

theorem restrictedSevenSourceCatalog_covers {κ : StdReaction → ℝ}
    (hcount : (activeReactions κ).card ≤ 7)
    (hfull : ∀ s : Reactant, ∃ e : StdReaction, e.val.1 = s ∧ 0 < κ e)
    (hrestricted : ∀ e, 0 < κ e → molecularity e.val.2 ≤ 2) :
    ∃ c : RestrictedSevenSourceCatalog, ∃ k : Reactant → ℝ,
      (∀ s, 0 < k s) ∧ liftRates c.toCatalog.reaction k = κ := by
  obtain ⟨c, k, hpos, hκ⟩ := sevenSourceCatalog_covers hcount hfull
  let c' : RestrictedSevenSourceCatalog := fun s =>
    ⟨(c s).val, (c s).property, hrestricted (c.reaction s) (by
      rw [← hκ, sourceIndexed_liftRates_self c.source_indexed]
      exact hpos s)⟩
  exact ⟨c', k, hpos, hκ⟩

end ZeroOneCRNT
