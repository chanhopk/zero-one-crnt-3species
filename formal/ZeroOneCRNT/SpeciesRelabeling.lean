module

public import ZeroOneCRNT.SevenSourceCatalog

set_option linter.style.header false

/-! Species relabeling of the reaction universe and its positive steady states. -/

@[expose] public section

namespace ZeroOneCRNT

open scoped BigOperators

/-- A complex is determined by its species membership bits. -/
def complexBits : Complex ≃ (Species → Bool) where
  toFun := present
  invFun b :=
    if b 0 then
      if b 1 then (if b 2 then 7 else 4) else (if b 2 then 5 else 1)
    else
      if b 1 then (if b 2 then 6 else 2) else (if b 2 then 3 else 0)
  left_inv := by decide
  right_inv := by
    intro b
    funext i
    revert b i
    decide

/-- The new membership bit at index `i` is the original bit at `σ.symm i`. -/
def relabelComplex (σ : Equiv.Perm Species) : Equiv.Perm Complex :=
  complexBits.trans ((Equiv.arrowCongr σ (Equiv.refl Bool)).trans complexBits.symm)

@[simp] theorem relabelComplex_present (σ : Equiv.Perm Species) (c : Complex) (i : Species) :
    present (relabelComplex σ c) i = present c (σ.symm i) :=
  congrFun (complexBits.apply_symm_apply _) i

theorem relabelComplex_molecularity (σ : Equiv.Perm Species) (c : Complex) :
    molecularity (relabelComplex σ c) = molecularity c := by
  unfold molecularity
  simp only [relabelComplex_present]
  exact σ.symm.sum_comp (fun i => if present c i then 1 else 0)

/-- The reactants are exactly the complexes of molecularity at most two. -/
def reactantAsComplex : Reactant ≃ {c : Complex // molecularity c ≤ 2} where
  toFun s := ⟨reactantComplex s, (reactant_iff_molecularity _).mp ⟨s, rfl⟩⟩
  invFun c := ⟨c.val.val, by
    obtain ⟨s, hs⟩ := (reactant_iff_molecularity _).mpr c.property
    rw [← hs]
    exact s.isLt⟩
  left_inv s := Fin.ext rfl
  right_inv c := Subtype.ext (Fin.ext rfl)

def relabelReactant (σ : Equiv.Perm Species) : Equiv.Perm Reactant :=
  reactantAsComplex.trans (((relabelComplex σ).subtypeEquiv
    (fun c => by rw [relabelComplex_molecularity])).trans reactantAsComplex.symm)

@[simp] theorem relabelReactant_complex (σ : Equiv.Perm Species) (s : Reactant) :
    reactantComplex (relabelReactant σ s) = relabelComplex σ (reactantComplex s) :=
  Fin.ext rfl

def relabelReaction (σ : Equiv.Perm Species) : Equiv.Perm StdReaction :=
  ((relabelReactant σ).prodCongr (relabelComplex σ)).subtypeEquiv (fun e => by
    change (reactantComplex e.1 ≠ e.2) ↔
      (reactantComplex (relabelReactant σ e.1) ≠ relabelComplex σ e.2)
    rw [relabelReactant_complex, (relabelComplex σ).injective.ne_iff])

def relabelState (σ : Equiv.Perm Species) (u : State) : State :=
  fromCoords (coord u ∘ σ.symm)

@[simp] theorem relabelState_coord (σ : Equiv.Perm Species) (u : State) (i : Species) :
    coord (relabelState σ u) i = coord u (σ.symm i) :=
  coord_fromCoords _ _

theorem relabelState_positive (σ : Equiv.Perm Species) (u : State) :
    Positive (relabelState σ u) ↔ Positive u := by
  simp only [positive_iff_coord, relabelState_coord]
  exact ⟨fun h i => by simpa using h (σ i), fun h i => h (σ.symm i)⟩

theorem relabelState_injective (σ : Equiv.Perm Species) :
    Function.Injective (relabelState σ) := by
  intro u v h
  apply state_ext
  intro i
  simpa using congrArg (fun s => coord s (σ i)) h

@[simp] theorem relabelState_zero (σ : Equiv.Perm Species) :
    relabelState σ (0, 0, 0) = (0, 0, 0) := by
  apply state_ext
  intro i
  have all_zero (j : Species) : coord (0, 0, 0) j = 0 := by
    fin_cases j <;> rfl
  rw [relabelState_coord, all_zero, all_zero]

theorem relabel_monomial (σ : Equiv.Perm Species) (s : Reactant) (u : State) :
    monomial (relabelReactant σ s) (relabelState σ u) = monomial s u := by
  rw [monomial_eq_mass_action, monomial_eq_mass_action]
  simp only [relabelReactant_complex, relabelComplex_present, relabelState_coord]
  exact σ.symm.prod_comp
    (fun i => if present (reactantComplex s) i then coord u i else 1)

theorem relabel_net (σ : Equiv.Perm Species) (e : StdReaction) (i : Species) :
    net (relabelReaction σ e) i = net e (σ.symm i) := by
  change stoich (relabelComplex σ e.val.2) i -
      stoich (reactantComplex (relabelReactant σ e.val.1)) i = _
  simp [net, stoich]

/-- Carry each original rate to the corresponding relabeled reaction. -/
def relabelRates (σ : Equiv.Perm Species) (κ : StdReaction → ℝ) : StdReaction → ℝ :=
  κ ∘ (relabelReaction σ).symm

theorem relabel_f (σ : Equiv.Perm Species) (κ : StdReaction → ℝ) (u : State) :
    f (relabelRates σ κ) (relabelState σ u) = relabelState σ (f κ u) := by
  apply state_ext
  intro i
  rw [relabelState_coord]
  simp only [f, coord_fromCoords]
  conv_lhs => rw [← Equiv.sum_comp (relabelReaction σ)]
  apply Finset.sum_congr rfl
  intro e _
  change (κ ((relabelReaction σ).symm ((relabelReaction σ) e)) *
      net (relabelReaction σ e) i *
      monomial (relabelReactant σ e.val.1) (relabelState σ u)) = _
  simp only [Equiv.symm_apply_apply, relabel_net, relabel_monomial]

theorem relabel_positive_steady_state (σ : Equiv.Perm Species) (κ : StdReaction → ℝ)
    (u : State) :
    (Positive (relabelState σ u) ∧ f (relabelRates σ κ) (relabelState σ u) = (0, 0, 0)) ↔
      (Positive u ∧ f κ u = (0, 0, 0)) := by
  rw [relabelState_positive, relabel_f]
  constructor
  · rintro ⟨hp, h⟩
    exact ⟨hp, relabelState_injective σ (h.trans (relabelState_zero σ).symm)⟩
  · rintro ⟨hp, h⟩
    exact ⟨hp, h ▸ relabelState_zero σ⟩

private theorem relabelState_slice (σ : Equiv.Perm Species) (u : State) (j : Species) (t : ℝ) :
    slice (relabelState σ u) j t = relabelState σ (slice u (σ.symm j) t) := by
  apply state_ext
  intro i
  simp only [slice, coord_fromCoords, relabelState_coord]
  by_cases hij : i = j
  · subst i
    simp
  · have hne : σ.symm i ≠ σ.symm j := fun h => hij (σ.symm.injective h)
    simp [Function.update_of_ne hij, Function.update_of_ne hne]

theorem relabel_dMonomial (σ : Equiv.Perm Species) (s : Reactant) (u : State) (j : Species) :
    dMonomial (relabelReactant σ s) (relabelState σ u) j = dMonomial s u (σ.symm j) := by
  have h := monomial_hasDerivAt (relabelReactant σ s) (relabelState σ u) j
  have hfun :
      (fun t => monomial (relabelReactant σ s) (slice (relabelState σ u) j t)) =
        (fun t => monomial s (slice u (σ.symm j) t)) :=
    funext fun t => by rw [relabelState_slice, relabel_monomial]
  rw [hfun, relabelState_coord] at h
  exact h.unique (monomial_hasDerivAt s u (σ.symm j))

/-- Relabeling conjugates the Jacobian by the species permutation. -/
theorem relabel_J_f (σ : Equiv.Perm Species) (κ : StdReaction → ℝ) (u : State) :
    J_f (relabelRates σ κ) (relabelState σ u) = Matrix.reindex σ σ (J_f κ u) := by
  ext i j
  change (∑ e, relabelRates σ κ e * net e i *
      dMonomial e.val.1 (relabelState σ u) j) =
    ∑ e, κ e * net e (σ.symm i) * dMonomial e.val.1 u (σ.symm j)
  conv_lhs => rw [← Equiv.sum_comp (relabelReaction σ)]
  apply Finset.sum_congr rfl
  intro e _
  change (κ ((relabelReaction σ).symm ((relabelReaction σ) e)) *
      net (relabelReaction σ e) i *
      dMonomial (relabelReactant σ e.val.1) (relabelState σ u) j) = _
  simp only [Equiv.symm_apply_apply, relabel_net, relabel_dMonomial]

theorem relabel_detJ_f (σ : Equiv.Perm Species) (κ : StdReaction → ℝ) (u : State) :
    detJ_f (relabelRates σ κ) (relabelState σ u) = detJ_f κ u := by
  rw [detJ_f, relabel_J_f, Matrix.det_reindex_self, detJ_f]

theorem relabel_nondegenerate_steady_state (σ : Equiv.Perm Species) (κ : StdReaction → ℝ)
    (u : State) :
    IsNondegeneratePosSS (relabelRates σ κ) (relabelState σ u) ↔
      IsNondegeneratePosSS κ u := by
  simp only [IsNondegeneratePosSS, ← and_assoc, relabel_positive_steady_state, relabel_detJ_f]

def relabelStateEquiv (σ : Equiv.Perm Species) : State ≃ State where
  toFun := relabelState σ
  invFun := relabelState σ.symm
  left_inv u := state_ext (fun i => by simp)
  right_inv u := state_ext (fun i => by simp)

/-- Relabeling bijectively transports physical nondegenerate positive equilibria. -/
def relabelNondegeneratePosSSEquiv (σ : Equiv.Perm Species) (κ : StdReaction → ℝ) :
    {u : State // IsNondegeneratePosSS κ u} ≃
      {u : State // IsNondegeneratePosSS (relabelRates σ κ) u} :=
  (relabelStateEquiv σ).subtypeEquiv fun u => (relabel_nondegenerate_steady_state σ κ u).symm

/-- Relabel both endpoints of every reaction in the catalog entry. -/
def relabelSevenSourceCatalog (σ : Equiv.Perm Species) (c : SevenSourceCatalog) :
    SevenSourceCatalog := fun s =>
  ⟨relabelComplex σ (c ((relabelReactant σ).symm s)).val, by
    have hsource : relabelComplex σ (reactantComplex ((relabelReactant σ).symm s)) =
        reactantComplex s := by
      rw [← relabelReactant_complex, Equiv.apply_symm_apply]
    rw [← hsource]
    exact (relabelComplex σ).injective.ne (c ((relabelReactant σ).symm s)).property⟩

theorem relabel_catalog_reaction (σ : Equiv.Perm Species) (c : SevenSourceCatalog)
    (s : Reactant) :
    (relabelSevenSourceCatalog σ c).reaction (relabelReactant σ s) =
      relabelReaction σ (c.reaction s) := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · change relabelComplex σ (c ((relabelReactant σ).symm (relabelReactant σ s))).val =
      relabelComplex σ (c s).val
    rw [Equiv.symm_apply_apply]

/-- After relabeling a catalog entry, each rate follows its reactant index. -/
theorem relabel_catalog_rates (σ : Equiv.Perm Species) (c : SevenSourceCatalog)
    (k : Reactant → ℝ) :
    liftRates (relabelSevenSourceCatalog σ c).reaction (k ∘ (relabelReactant σ).symm) =
      relabelRates σ (liftRates c.reaction k) := by
  funext e
  simp only [liftRates, relabelRates, Function.comp_apply]
  conv_lhs => rw [← Equiv.sum_comp (relabelReactant σ)]
  apply Finset.sum_congr rfl
  intro s _
  simp only [Equiv.symm_apply_apply, relabel_catalog_reaction, Equiv.symm_apply_eq]

theorem relabel_catalog_restricted (σ : Equiv.Perm Species) (c : SevenSourceCatalog) :
    (∀ s, molecularity ((relabelSevenSourceCatalog σ c) s).val ≤ 2) ↔
      (∀ s, molecularity (c s).val ≤ 2) := by
  change (∀ s, molecularity (relabelComplex σ (c ((relabelReactant σ).symm s)).val) ≤ 2) ↔ _
  simp only [relabelComplex_molecularity]
  constructor
  · intro h s
    have hs := h (relabelReactant σ s)
    change molecularity (c ((relabelReactant σ).symm (relabelReactant σ s))).val ≤ 2 at hs
    rwa [Equiv.symm_apply_apply] at hs
  · intro h s
    exact h ((relabelReactant σ).symm s)

end ZeroOneCRNT
