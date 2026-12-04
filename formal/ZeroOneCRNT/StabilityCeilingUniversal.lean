module

public import ZeroOneCRNT.StabilityCeilingAlternation
public import ZeroOneCRNT.StabilityCeilingPersistence
public import ZeroOneCRNT.StabilityCeilingCone
public import ZeroOneCRNT.StabilityCeilingDenseSigns
public import ZeroOneCRNT.Cone42Witness
public import ZeroOneCRNT.LowMixed

set_option linter.style.header false

/-! Density and degree persistence give the unrestricted three-attractor cap. -/

@[expose] public section

namespace ZeroOneCRNT.StabilityCeilingUniversal

open Filter Set LowMixed StabilityCeilingDynamics StabilityCeilingFlow StabilityCeilingDegree
  StabilityCeilingGraph StabilityCeilingFiber StabilityCeilingAlternation
  StabilityCeilingPersistence StabilityCeilingCone
open scoped Topology

private def ones : Coeff21 where
  coeff _ _ := 1
  nonneg _ _ := zero_le_one

private noncomputable def perturb (p : Coeff21) (q : ℝ × Vec) (u : Vec) : Vec :=
  physicalField p u + q.1 • physicalField ones u - q.2

private theorem perturb_smooth (p : Coeff21) :
    ContDiff ℝ ⊤ (fun qu : (ℝ × Vec) × Vec => perturb p qu.1 qu.2) := by
  have hP := physicalField_smooth p
  have h₁ := physicalField_smooth ones
  unfold perturb
  fun_prop

private def filledCoeff (p : Coeff21) (ε : ℝ) (b : Vec) (hε : 0 < ε) (hb : ∀ i, b i < ε) :
    Coeff21 where
  coeff i r := p.coeff i r + ε - if r = 0 then b i else 0
  nonneg i r := by
    split
    · linarith only [hb i, p.nonneg i r]
    · linarith only [hε, p.nonneg i r]

private theorem filledCoeff_strict (p : Coeff21) {ε : ℝ} {b : Vec} (hε : 0 < ε)
    (hb : ∀ i, b i < ε) : ∀ i r, 0 < (filledCoeff p ε b hε hb).coeff i r := by
  intro i r
  change 0 < p.coeff i r + ε - if r = 0 then b i else 0
  split
  · linarith only [hb i, p.nonneg i r]
  · linarith only [hε, p.nonneg i r]

private theorem physicalField_filledCoeff (p : Coeff21) {ε : ℝ} {b : Vec} (hε : 0 < ε)
    (hb : ∀ i, b i < ε) : physicalField (filledCoeff p ε b hε hb) = perturb p (ε, b) := by
  funext u i
  simp only [perturb, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, physicalField, f21,
    coord_fromCoords, filledCoeff, signed, Fin.sum_univ_succ, ones]
  fin_cases i <;> simp [consumes, present, reactantComplex, monomial, fromCoords] <;> ring

private theorem quadraticMatrix_filledCoeff (p : Coeff21) {ε : ℝ} {b : Vec} (hε : 0 < ε)
    (hb : ∀ i, b i < ε) :
    quadraticMatrix (filledCoeff p ε b hε hb) = quadraticMatrix p + ε • quadraticMatrix ones := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quadraticMatrix, row, rowReactant, filledCoeff, ones, smul_eq_mul] <;> ring

private theorem detAt_ne_zero_of_onto {F : Vec → Vec} {u : Vec}
    (h : Function.Surjective (fderiv ℝ F u)) : detAt F u ≠ 0 := by
  let L := (fderiv ℝ F u).toLinearMap
  have hL : Function.Surjective L := h
  let E := LinearEquiv.ofBijective L ⟨LinearMap.injective_iff_surjective.mpr hL, hL⟩
  have he := E.isUnit_det'
  change IsUnit (LinearMap.det L) at he
  rw [← Matrix.toLin'_toMatrix' L, LinearMap.det_toLin'] at he
  have hmat : LinearMap.toMatrix' L = jac F u := by
    ext i j
    rw [LinearMap.toMatrix'_apply]
    rfl
  rw [hmat] at he
  exact he.ne_zero

private theorem exists_filled_regular_approximation (sard : SardFacts) (p : Coeff21)
    {W : Set (ℝ × Vec)} (hW : W ∈ 𝓝 (0 : ℝ × Vec)) :
    ∃ q ∈ W, ∃ c : Coeff21, (∀ i r, 0 < c.coeff i r) ∧
      physicalField c = perturb p q ∧
      quadraticMatrix c = quadraticMatrix p + q.1 • quadraticMatrix ones ∧
      (∀ u ∈ orthant, physicalField c u = 0 → detAt (physicalField c) u ≠ 0) := by
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.mp hW
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ A ∧ 0 < ε := by
    filter_upwards [(show ∀ᶠ ε in 𝓝 0, ε ∈ A from hA).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with ε hε ha
    exact ⟨hε, ha⟩
  obtain ⟨ε, hεA, hε⟩ := hev.exists
  have hB' : B ∩ {b : Vec | ∀ i, b i < ε} ∈ 𝓝 (0 : Vec) := by
    refine inter_mem hB (eventually_all.mpr fun i => ?_)
    exact (continuous_apply i).continuousAt.eventually (eventually_lt_nhds hε)
  obtain ⟨δ, hδ, hδB⟩ := Metric.mem_nhds_iff.mp hB'
  let F : Vec → Vec := perturb p (ε, 0)
  have hF : ContDiffOn ℝ ⊤ F orthant :=
    ((perturb_smooth p).comp (contDiff_const.prodMk contDiff_id)).contDiffOn
  obtain ⟨b, hb, hreg⟩ := arbitrarily_close_regular_values sard orthant_open hF 0 hδ
  obtain ⟨hbB, hbε⟩ := hδB hb
  let c := filledCoeff p ε b hε hbε
  have heq : physicalField c = perturb p (ε, b) := physicalField_filledCoeff p hε hbε
  refine ⟨(ε, b), hAB ⟨hεA, hbB⟩, c, filledCoeff_strict p hε hbε, heq,
    quadraticMatrix_filledCoeff p hε hbε, ?_⟩
  have hshift : physicalField c = fun u => F u - b := by
    rw [heq]
    funext u
    simp [F, perturb]
  intro u hu hzero
  rw [hshift] at hzero
  have he : F u = b := sub_eq_zero.mp hzero
  have hd := detAt_ne_zero_of_onto (hreg u hu he)
  have hj : jac (physicalField c) u = jac F u := by unfold jac; rw [hshift, fderiv_sub_const]
  simpa only [detAt, hj] using hd

private theorem strictly_positive_coeff_graph (p : Coeff21) (hp : ∀ i r, 0 < p.coeff i r) :
    ∃ g : PositiveGraph p, g.domain = Ioi 0 := by
  have hr (i : Species) (k : Fin 7) : 0 < row p i k := hp _ _
  have hn (y z : ℝ) (hy : 0 < y) (hz : 0 < z) : 0 < N1 p y z := by
    simp only [N1, numeratorPoly, Bilinear.eval]
    exact add_pos (add_pos (add_pos (hr 0 0) (mul_pos (hr 0 1) hy)) (mul_pos (hr 0 2) hz))
      (mul_pos (mul_pos (hr 0 3) hy) hz)
  have hd (y z : ℝ) (hy : 0 < y) (hz : 0 < z) : 0 < D1 p y z := by
    simp only [D1, denominatorPoly, Bilinear.eval, zero_mul, add_zero]
    exact add_pos (add_pos (hr 0 4) (mul_pos (hr 0 5) hy)) (mul_pos (hr 0 6) hz)
  have ha (i : Species) (j k : Fin 7) {z : ℝ} (hz : 0 < z) :
      0 < row p i j + row p i k * z := add_pos (hr _ _) (mul_pos (hr _ _) hz)
  have hk₀ : positiveOnAxis (K0 ∘ ofCoeff21 p) := fun z hz =>
    add_pos (mul_pos (ha 1 0 2 hz) (ha 0 4 6 hz)) (mul_pos (ha 1 1 3 hz) (ha 0 0 2 hz))
  have hk₂ : positiveOnAxis (K2 ∘ ofCoeff21 p) := fun z hz =>
    add_pos (mul_pos (hr 0 5) (ha 1 4 6 hz)) (mul_pos (hr 1 5) (ha 0 1 3 hz))
  exact exists_graph_full_axis p hn hd hk₀ hk₂

private theorem attractor_count_le_of_dense_regular_bound (D : DegreeFacts)
    (L : LocalFlowExistence) (sard : SardFacts)
    (bkk : SevenMonomialBound) (p : Coeff21) (s : Finset Vec)
    (hs : ∀ x ∈ s, AsymptoticallyStableIn (physicalField p) orthant x)
    {W : Set (ℝ × Vec)} (hW : W ∈ 𝓝 0) {cap : ℕ}
    (hbound : ∀ q ∈ W, ∀ c : Coeff21, (∀ i r, 0 < c.coeff i r) →
      quadraticMatrix c = quadraticMatrix p + q.1 • quadraticMatrix ones →
      (∀ u ∈ orthant, physicalField c u = 0 → detAt (physicalField c) u ≠ 0) →
      {u | u ∈ orthant ∧ physicalField c u = 0 ∧ detAt (physicalField c) u < 0}.encard ≤ cap) :
    s.card ≤ cap := by
  classical
  have hf0 : (fun u => perturb p 0 u) = physicalField p := by
    funext u
    simp [perturb]
  have h₀ : ContDiff ℝ 1 (fun u => perturb p 0 u) := hf0.symm ▸
    (physicalField_smooth p).of_le le_top
  have hstay := eventually_persist_attractors D L orthant_open _ (perturb_smooth p).continuous
    0 h₀ s (by simpa only [hf0] using hs)
  obtain ⟨q, hq, c, hc, he, hmat, hr⟩ := exists_filled_regular_approximation sard p (hstay.and hW)
  have hfin : {u | u ∈ orthant ∧ physicalField c u = 0}.Finite :=
    Set.finite_of_encard_le_coe (regular_positive_root_count bkk c hr)
  have hcap := hbound q hq.2 c hc hmat hr
  rw [he] at hfin hr hcap
  obtain ⟨ψ, hinj, hψ⟩ := hq.1 ((perturb_smooth p).of_le le_top |>.comp
    (contDiff_const.prodMk contDiff_id)) hr hfin
  let R := Finset.univ.image ψ
  have hsub : (R : Set Vec) ⊆ {u | u ∈ orthant ∧ perturb p q u = 0 ∧
      detAt (perturb p q) u < 0} := by
    intro u hu
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hu
    exact hψ x
  have hcard : R.card = s.card := by simp [R, Finset.card_image_of_injective _ hinj]
  have hle := (Set.encard_le_encard hsub).trans hcap
  rw [Set.encard_coe_eq_coe_finsetCard, hcard] at hle
  exact_mod_cast hle

/-- Every finite family of distinct positive attractors of the physical field
has at most three members. This includes attractors of singular fields. -/
theorem at_most_three_attractors (D : DegreeFacts) (L : LocalFlowExistence) (sard : SardFacts)
    (bkk : SevenMonomialBound) (p : Coeff21) (s : Finset Vec)
    (hs : ∀ x ∈ s, AsymptoticallyStableIn (physicalField p) orthant x) : s.card ≤ 3 := by
  apply attractor_count_le_of_dense_regular_bound D L sard bkk p s hs
    (W := univ) univ_mem
  intro _ _ c hc _ hr
  obtain ⟨g, hg⟩ := strictly_positive_coeff_graph c hc
  exact regular_graph_negative_det_encard_le_three bkk c g
    (hg ▸ inferInstanceAs (OrdConnected (Ioi (0 : ℝ)))) hr

/-- Both positive endpoint signs imply the physical two-attractor cap. This
uses the scalar crossing count directly in place of the global degree sum. -/
theorem at_most_two_attractors_of_positive_quadratic_det (D : DegreeFacts)
    (L : LocalFlowExistence) (sard : SardFacts) (bkk : SevenMonomialBound)
    (p : Coeff21) (hp : 0 < (quadraticMatrix p).det) (s : Finset Vec)
    (hs : ∀ u ∈ s, AsymptoticallyStableIn (physicalField p) orthant u) : s.card ≤ 2 := by
  let B : ℝ × Vec → Matrix Species Species ℝ :=
    fun q => quadraticMatrix p + q.1 • quadraticMatrix ones
  have hB : Continuous B := by dsimp [B]; fun_prop
  let W := {q | 0 < (B q).det}
  have hW : W ∈ 𝓝 0 := (isOpen_lt continuous_const hB.matrix_det).mem_nhds
    (by simpa [B] using hp)
  apply attractor_count_le_of_dense_regular_bound D L sard bkk p s hs hW
  intro q hq c hc hmat hreg
  have hdet : 0 < (quadraticMatrix c).det := hmat ▸ hq
  obtain ⟨g, haxis⟩ := strictly_positive_coeff_graph c hc
  exact regular_graph_negative_det_encard_le_two_of_positive_ends bkk c g haxis hreg
    (StabilityCeilingDenseSigns.dense_residual_pos_near_zero c hc g haxis)
    (StabilityCeilingDenseSigns.dense_residual_eventually_pos_of_det_pos c hc hdet g haxis)

private theorem encard_le_of_finset_card_le {S : Set Vec} {cap : ℕ}
    (hcap : ∀ T : Finset Vec, (T : Set Vec) ⊆ S → T.card ≤ cap) : S.encard ≤ cap := by
  classical
  by_contra! h
  have hnext : ((cap + 1 : ℕ) : ℕ∞) ≤ S.encard := by
    by_cases e : S.encard = ⊤
    · rw [e]; exact le_top
    · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp e
      rw [← hn] at h ⊢
      exact_mod_cast (show cap + 1 ≤ n from Nat.succ_le_iff.mpr (by exact_mod_cast h))
  obtain ⟨T, hT, hcard⟩ := Set.exists_subset_encard_eq hnext
  have hfin : T.Finite := Set.finite_of_encard_eq_coe hcard
  have hbound := hcap hfin.toFinset (fun _ hu => hT (hfin.mem_toFinset.mp hu))
  have hcount : hfin.toFinset.card = cap + 1 := by
    exact_mod_cast (hfin.encard_eq_coe_toFinset_card.symm.trans hcard)
  omega

/-- The unrestricted bound on the entire attractor set. -/
theorem attractor_encard_le_three (D : DegreeFacts) (L : LocalFlowExistence) (sard : SardFacts)
    (bkk : SevenMonomialBound) (p : Coeff21) :
    {u | AsymptoticallyStableIn (physicalField p) orthant u}.encard ≤ 3 := by
  apply encard_le_of_finset_card_le (cap := 3)
  exact fun s hs => at_most_three_attractors D L sard bkk p s (fun _ hu => hs hu)

/-- The bound on the entire attractor set when the quadratic coefficient
determinant is positive. -/
theorem attractor_encard_le_two_of_positive_quadratic_det (D : DegreeFacts) (L : LocalFlowExistence)
    (sard : SardFacts) (bkk : SevenMonomialBound) (p : Coeff21) (hp : 0 < (quadraticMatrix p).det) :
    {u | AsymptoticallyStableIn (physicalField p) orthant u}.encard ≤ 2 := by
  apply encard_le_of_finset_card_le (cap := 2)
  exact fun s hs => at_most_two_attractors_of_positive_quadratic_det D L sard bkk p hp s
    (fun _ hu => hs hu)

/-- Any physical quadratic zero-one field has at most two regular positive
equilibria with positive determinant. Each such root persists with its sign
under density and Sard regularization, regardless of other singular roots. -/
theorem positive_det_encard_le_two (sard : SardFacts) (bkk : SevenMonomialBound)
    (p : Coeff21) :
    {u | u ∈ orthant ∧ physicalField p u = 0 ∧ 0 < detAt (physicalField p) u}.encard ≤ 2 := by
  classical
  apply encard_le_of_finset_card_le (cap := 2)
  intro s hs
  let F : (ℝ × Vec) × Vec → Vec := fun q => perturb p q.1 q.2
  have hF : ContDiff ℝ 1 F := (perturb_smooth p).of_le le_top
  have hF₀ : (fun u => F (0, u)) = physicalField p := by
    funext u
    simp [F, perturb]
  have hroot (u : s) := hs (Finset.mem_coe.mpr u.2)
  have hcontinuation (u : s) := implicit_root hF
    (show F (0, (u : Vec)) = 0 from congrFun hF₀ u ▸ (hroot u).2.1)
    (show detAt (fun v => F (0, v)) u ≠ 0 from hF₀ ▸ (hroot u).2.2.ne')
  choose ψ hψ hzero _ using hcontinuation
  have hpos : ∀ᶠ q in 𝓝 (0 : ℝ × Vec), ∀ u : s,
      ψ u q ∈ orthant ∧ 0 < detAt (fun v => F (q, v)) (ψ u q) := by
    apply eventually_all.mpr
    intro u
    have hu : ∀ᶠ q in 𝓝 (0 : ℝ × Vec), ψ u q ∈ orthant :=
      hψ u (orthant_open.mem_nhds (hroot u).1)
    have ht : Tendsto (fun q => (q, ψ u q)) (𝓝 0) (𝓝 (0, (u : Vec))) :=
      tendsto_id.prodMk_nhds (hψ u)
    have hd : 0 < detAt (fun v => F (0, v)) u := by rw [hF₀]; exact (hroot u).2.2
    exact hu.and (ht.eventually ((continuous_parameter_det hF).continuousAt.eventually
      (eventually_gt_nhds hd)))
  have hinj : ∀ᶠ q in 𝓝 (0 : ℝ × Vec), Function.Injective (fun u => ψ u q) := by
    have hsep : ∀ᶠ q in 𝓝 (0 : ℝ × Vec), ∀ u v : s, u ≠ v → ψ u q ≠ ψ v q := by
      refine eventually_all.mpr fun u => eventually_all.mpr fun v => ?_
      by_cases e : u = v
      · exact Eventually.of_forall fun _ hn => (hn e).elim
      · have huv : (u : Vec) ≠ v := fun he => e (Subtype.ext he)
        have hnear := (hψ u).prodMk_nhds (hψ v)
        have hopen : IsOpen {a : Vec × Vec | a.1 ≠ a.2} :=
          (isClosed_eq continuous_fst continuous_snd).isOpen_compl
        filter_upwards [hnear.eventually (hopen.mem_nhds huv)] with q hq
        exact fun _ => hq
    exact hsep.mono fun _ h u v he => by by_contra hn; exact h u v hn he
  obtain ⟨q, hq, c, hc, heq, _, hreg⟩ :=
    exists_filled_regular_approximation sard p (hpos.and (hinj.and (eventually_all.mpr hzero)))
  obtain ⟨g, hg⟩ := strictly_positive_coeff_graph c hc
  have hcap := regular_graph_positive_det_encard_le_two bkk c g hg hreg
    (StabilityCeilingDenseSigns.dense_residual_pos_near_zero c hc g hg)
  let R := Finset.univ.image (fun u => ψ u q)
  have hsub : (R : Set Vec) ⊆ {u | u ∈ orthant ∧ physicalField c u = 0 ∧
      0 < detAt (physicalField c) u} := by
    intro u hu
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hu
    rw [heq]
    exact ⟨(hq.1 x).1, hq.2.2 x, (hq.1 x).2⟩
  have hcard : R.card = s.card := by simp [R, Finset.card_image_of_injective _ hq.2.1]
  have hle := (Set.encard_le_encard hsub).trans hcap
  rw [Set.encard_coe_eq_coe_finsetCard, hcard] at hle
  exact_mod_cast hle

/-- The restricted cone attains the bound using the exact eight-reaction witness. -/
theorem cone42_attains_three_attractors (lin : HurwitzLinearization) :
    ∃ p : Coeff21, InCone42 p ∧ ∃ a : Fin 3 → Vec, Function.Injective a ∧
      ∀ i, AsymptoticallyStableIn (physicalField p) orthant (a i) := by
  obtain ⟨hκ, hs, _, u, hinj, _, hpos, _, hsign⟩ :=
    exists_cone42_m8_five_nondeg_pos_ss_tristable
  let κ := cone42M8Rates
  let p := coeffOfRates κ hκ
  have hagree := coeffOfRates_agrees κ hκ
  have hcone : InCone42 p := (equiv_42_cone p).mp ⟨κ, hκ, hs, hagree.1.symm, hagree.2.symm⟩
  let idx (i : Fin 3) : Fin 5 := ⟨2 * i.val, by omega⟩
  have hidx : Function.Injective idx := by
    intro i j h
    apply Fin.ext
    have he := congrArg Fin.val h
    change 2 * i.val = 2 * j.val at he
    omega
  refine ⟨p, hcone, fun i => coord (u (idx i)), ?_, ?_⟩
  · intro i j h
    exact hidx (hinj (by simpa only [fromCoords_coord] using congrArg fromCoords h))
  · intro i
    have hi := hpos (idx i)
    have hpd : IsPosSS21 p (u (idx i)) := ⟨hi.1, by
      change f21 (coeffOfRates κ hκ) (u (idx i)) = (0, 0, 0)
      rw [hagree.1]
      exact hi.2.1⟩
    have hp : (idx i).val % 2 = 0 := by dsimp [idx]; omega
    have hd : detJ21 p (u (idx i)) < 0 := by
      change (J21 (coeffOfRates κ hκ) (u (idx i))).det < 0
      rw [hagree.2]
      have hs' := hsign (idx i)
      rw [ite_eq_left hp] at hs'
      exact hs'
    exact attractor_of_det_neg lin p _ hpd hd

end ZeroOneCRNT.StabilityCeilingUniversal
