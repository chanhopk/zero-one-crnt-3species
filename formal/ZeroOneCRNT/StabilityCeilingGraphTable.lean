module

public import ZeroOneCRNT.StabilityCeilingCenterTrajectories
public import ZeroOneCRNT.StabilityCeilingJoint

set_option linter.style.header false

/-! Ordered signs and physical counts on a connected positive graph. -/

@[expose] public section

namespace ZeroOneCRNT.StabilityCeilingGraphTable

open Filter Set Metric LowMixed StabilityCeilingDynamics StabilityCeilingFlow
  StabilityCeilingFlowIndex StabilityCeilingGraph StabilityCeilingResidual
  StabilityCeilingMultiplicity
  StabilityCeilingSingular StabilityCeilingPhysicalCenter StabilityCeilingCenterTrajectories
  StabilityCeilingJoint StabilityCeilingCounts
open scoped Topology

/-- Physical positive equilibria on a graph are exactly the reconstructed residual zeros. -/
theorem graph_equilibrium_iff {p : Coeff21} (g : PositiveGraph p) (u : Vec) :
    (u ∈ orthant ∧ physicalField p u = 0) ↔
      u 2 ∈ g.domain ∧ residual g (u 2) = 0 ∧ u = graphState g (u 2) 0 := by
  constructor
  · rintro ⟨hp, hu⟩
    have hpair := (g.positive_pair_iff (u 2) (u 0) (u 1)).mp
      ⟨hp 2, hp 0, hp 1, congrFun hu 0, congrFun hu 1⟩
    obtain ⟨hg, hx, hy⟩ := hpair
    have hz := congrFun hu 2
    refine ⟨hg, ?_, ?_⟩
    · change coord (f21 p (u 0, u 1, u 2)) 2 = 0 at hz
      simpa only [hx, hy, StabilityCeilingResidual.residual] using hz
    · funext i
      fin_cases i
      · simpa [graphState, coord] using hx
      · simpa [graphState, coord] using hy
      · simp [graphState, coord]
  · rintro ⟨hg, hz, he⟩
    let z := u 2
    obtain ⟨hzz, hx, hy⟩ := g.positive_of_mem z hg
    have hpair := (g.positive_pair_iff z (g.x z) (g.y z)).mpr ⟨hg, rfl, rfl⟩
    have hu : u = coord (g.x z, g.y z, z) := he.trans (by simp [graphState, z])
    rw [hu]
    refine ⟨(positive_iff_coord _).mp ⟨hx, hy, hzz⟩, ?_⟩
    rw [physicalField, fromCoords_coord]
    funext i
    fin_cases i
    · exact hpair.2.2.2.1
    · exact hpair.2.2.2.2
    · exact hz

private theorem mem_graph_equilibrium {p : Coeff21} (g : PositiveGraph p) {z : ℝ}
    (hz : z ∈ g.domain) (he : residual g z = 0) :
    graphState g z 0 ∈ orthant ∧ physicalField p (graphState g z 0) = 0 := by
  have hz' : graphState g z 0 2 = z := by simp [graphState, coord]
  apply (graph_equilibrium_iff g _).mpr
  rw [hz']
  exact ⟨hz, he, rfl⟩

private theorem leading_order_eq_derivative_at_simple {f : ℝ → ℝ} {z a : ℝ}
    (hz : f z = 0) (hd : DifferentiableAt ℝ f z)
    (ha : LeadingOrder (fun t => f (z + t)) 1 a) : a = deriv f z := by
  have htranslate : HasDerivAt (fun t => f (z + t)) (deriv f z) 0 := by
    have ht := (hasDerivAt_id' (0 : ℝ)).const_add z
    have hd' : HasDerivAt f (deriv f z) (z + 0) := by
      simpa only [add_zero] using hd.hasDerivAt
    simpa only [Function.comp_def, mul_one] using hd'.comp 0 ht
  have he : slope (fun t => f (z + t)) 0 = fun t => f (z + t) / t ^ 1 := by
    funext t
    rw [slope_def_field, sub_zero, add_zero, hz, sub_zero, pow_one]
  exact tendsto_nhds_unique ha (he ▸ htranslate.tendsto_slope)

private theorem local_signs {f : ℝ → ℝ} {z a : ℝ} {m : ℕ}
    (ha : a ≠ 0) (h : LeadingOrder (fun t => f (z + t)) m a) :
    (∀ᶠ w in 𝓝[<] z, (0 < f w ↔ 0 < a * (-1) ^ m)) ∧
    (∀ᶠ w in 𝓝[>] z, (0 < f w ↔ 0 < a)) := by
  have ht : Tendsto (fun w : ℝ => w - z) (𝓝 z) (𝓝 0) := by
    have hc : ContinuousAt (fun w : ℝ => w - z) z := by fun_prop
    simpa only [sub_self] using hc.tendsto
  have ht' (b : Bool) :
      Tendsto (fun w : ℝ => w - z) (𝓝[if b then Iio z else Ioi z] z) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨ht.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hne : w ≠ z := by
      cases b
      · exact (show z < w from hw).ne'
      · exact (show w < z from hw).ne
    exact sub_ne_zero.mpr hne
  constructor
  · filter_upwards [(ht' true).eventually (leadingOrder_eventually_sign ha h),
      self_mem_nhdsWithin] with w hw hlt
    have hlt' : 0 < z - w := sub_pos.mpr hlt
    have he : w - z = (-1) * (z - w) := by ring
    rw [show z + (w - z) = w by ring, he, mul_pow, ← mul_assoc] at hw
    rw [hw.1, mul_pos_iff]
    simp [pow_pos hlt' m, not_lt_of_ge (pow_pos hlt' m).le]
  · filter_upwards [(ht' false).eventually (leadingOrder_eventually_sign ha h),
      self_mem_nhdsWithin] with w hw hlt
    have hp : 0 < w - z := sub_pos.mpr hlt
    rw [show z + (w - z) = w by ring] at hw
    rw [hw.1, mul_pos_iff]
    simp [pow_pos hp m, not_lt_of_ge (pow_pos hp m).le]

private theorem consecutive_signs_agree {f : ℝ → ℝ} {a b : ℝ} {P Q : Prop}
    (hab : a < b) (hc : ContinuousOn f (Icc a b))
    (hgap : ∀ x ∈ Ioo a b, f x ≠ 0)
    (ha : ∀ᶠ x in 𝓝[>] a, (0 < f x ↔ P))
    (hb : ∀ᶠ y in 𝓝[<] b, (0 < f y ↔ Q)) : P ↔ Q := by
  let c := (a + b) / 2
  have hac : a < c := by dsimp [c]; linarith only [hab]
  have hcb : c < b := by dsimp [c]; linarith only [hab]
  have hxa : ∀ᶠ x in 𝓝 a, x < c := Iio_mem_nhds hac
  have hyb : ∀ᶠ y in 𝓝 b, c < y := Ioi_mem_nhds hcb
  have hxE : ∀ᶠ x in 𝓝[>] a, a < x ∧ x < c ∧ (0 < f x ↔ P) := by
    filter_upwards [self_mem_nhdsWithin, hxa.filter_mono nhdsWithin_le_nhds, ha]
      with x hx hxc hs
    exact ⟨hx, hxc, hs⟩
  have hyE : ∀ᶠ y in 𝓝[<] b, c < y ∧ y < b ∧ (0 < f y ↔ Q) := by
    filter_upwards [hyb.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin, hb]
      with y hy hyb hs
    exact ⟨hy, hyb, hs⟩
  obtain ⟨x, hax, hxc, hx⟩ := hxE.exists
  obtain ⟨y, hcy, hyb, hy⟩ := hyE.exists
  have hcont : ContinuousOn f (Icc x y) := hc.mono fun _ hh =>
    ⟨hax.le.trans hh.1, hh.2.trans hyb.le⟩
  exact hx.symm.trans ((zero_free_interval_sign hax hyb (hxc.trans hcy).le hcont hgap).trans hy)

private theorem root_signs_chain {f : ℝ → ℝ} {I : Set ℝ} (hI : OrdConnected I)
    (hc : ContinuousOn f I) (roots : List ℝ) (hsort : roots.SortedLT)
    (hroot : ∀ z, z ∈ roots ↔ z ∈ I ∧ f z = 0)
    (label : ℝ → Bool × Bool)
    (hsides : ∀ z ∈ roots,
      (∀ᶠ w in 𝓝[<] z, (0 < f w ↔ (label z).1 = true)) ∧
      (∀ᶠ w in 𝓝[>] z, (0 < f w ↔ (label z).2 = true))) :
    (roots.map label).IsChain fun a b => a.2 = b.1 := by
  rw [List.isChain_map, List.isChain_iff_getElem]
  intro n hn
  have hn₀ : n < roots.length := by omega
  let a := roots[n]
  let b := roots[n + 1]
  have haMem : a ∈ roots := List.getElem_mem hn₀
  have hbMem : b ∈ roots := List.getElem_mem hn
  have hab : a < b := hsort.strictMono_get (by simp)
  have haI := (hroot a).mp haMem
  have hbI := (hroot b).mp hbMem
  have habI := hI.out haI.1 hbI.1
  have hgap : ∀ x ∈ Ioo a b, f x ≠ 0 := by
    intro x hx hz
    have hxI := habI ⟨hx.1.le, hx.2.le⟩
    obtain ⟨k, hk, he⟩ := List.getElem_of_mem ((hroot x).mpr ⟨hxI, hz⟩)
    have hnk : n < k := by
      by_contra! hkn
      have hle : roots[k] ≤ roots[n] := hsort.strictMono_get.monotone (by simpa using hkn)
      rw [he] at hle
      exact (not_lt_of_ge hle) hx.1
    have hkn : k < n + 1 := by
      by_contra! hnk'
      have hle : roots[n + 1] ≤ roots[k] := hsort.strictMono_get.monotone (by simpa using hnk')
      rw [he] at hle
      exact (not_lt_of_ge hle) hx.2
    omega
  have he := consecutive_signs_agree hab (hc.mono habI) hgap
    (hsides a haMem).2 (hsides b hbMem).1
  exact Bool.eq_iff_iff.mpr he

private theorem graph_encard_eq {p : Coeff21} (g : PositiveGraph p)
    (S : Set Vec) (R : Finset ℝ)
    (hS : ∀ u, u ∈ S ↔ u 2 ∈ R ∧ u = graphState g (u 2) 0) :
    S.encard = R.card := by
  have hz (z : ℝ) : graphState g z 0 2 = z := by simp [graphState, coord]
  let e : S ≃ (R : Set ℝ) :=
    ⟨fun u => ⟨u.1 2, ((hS u).mp u.2).1⟩,
      fun z => ⟨graphState g z 0, (hS _).mpr (by rw [hz]; exact ⟨z.2, rfl⟩)⟩,
      fun u => Subtype.ext ((hS u).mp u.2).2.symm,
      fun z => Subtype.ext (hz z)⟩
  rw [Set.encard_congr e, Set.encard_coe_eq_coe_finsetCard]

private theorem sorted_count (R : Finset ℝ) (P : ℝ → Bool) :
    R.sort.countP P = (R.filter fun z => P z).card := by
  classical
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup
    ((Finset.sort_nodup R (· ≤ ·)).filter P)]
  congr 1
  ext x
  simp

private theorem graph_det {p : Coeff21} (g : PositiveGraph p) {z : ℝ} (hz : z ∈ g.domain) :
    detAt (physicalField p) (graphState g z 0) =
      ((J21 p (g.x z, g.y z, z)).submatrix (Fin.castSucc : Fin 2 → Species) Fin.castSucc).det *
        deriv (residual g) z := by
  rw [physicalField_detAt, show graphState g z 0 = coord (g.x z, g.y z, z) by simp [graphState],
    fromCoords_coord]
  exact detJ21_eq_block_mul_residual_deriv g hz

set_option maxHeartbeats 850000 in
-- The proof elaborates several finite filters whose predicates depend on analytic orders.
/-- The full ordered sign list of a nonzero connected graph supplies the
count data for both joint-table rows, including singular crossings. -/
theorem connected_graph_count_data
    (D : DegreeFacts) (L : LocalFlowExistence) (lin : HurwitzLinearization)
    (sard : SardFacts) (bkk : SevenMonomialBound)
    (existence : CenterManifoldExistence) (transfer : CenterManifoldReduction)
    (phase : ScalarPhaseLine) {p : Coeff21} (g : PositiveGraph p) (hc : OrdConnected g.domain)
    (hnz : ∃ z ∈ g.domain, residual g z ≠ 0)
    (hloss : ∀ z ∈ g.domain, residual g z = 0 → ∀ i, 0 < negativeSum p (g.x z, g.y z, z) i) :
    Nonempty (GraphCountData p (regularPositiveEquilibria p).encard.toNat
      (positiveAttractors p).encard.toNat) := by
  classical
  obtain ⟨roots, hroots, hweight⟩ := residual_weighted_roots_le_five g hc hnz
  let order := analyticOrderNatAt (residual g)
  let dir := deriv (residual g)
  let Reg (z : ℝ) := dir z ≠ 0
  let OddRoot (z : ℝ) := Odd (order z)
  have hfactors (z : roots) : ∃ a ≠ 0,
      LeadingOrder (fun t => residual g ((z : ℝ) + t)) (order z) a := by
    have hz := ((hroots z).mp z.2).1
    exact leadingOrder_of_analyticOrder (residual_analytic g z hz)
      (Nat.cast_analyticOrderNatAt (residual_order_ne_top g hc hnz hz)).symm
  choose a₀ a₀_ne a₀_eq using hfactors
  let a (z : ℝ) := if hz : z ∈ roots then a₀ ⟨z, hz⟩ else 0
  have hane (z) (hz : z ∈ roots) : a z ≠ 0 := by simpa [a, hz] using a₀_ne ⟨z, hz⟩
  have halead (z) (hz : z ∈ roots) :
      LeadingOrder (fun t => residual g (z + t)) (order z) (a z) := by
    simpa [a, hz] using a₀_eq ⟨z, hz⟩
  have horder (z) (hz : z ∈ roots) (hr : Reg z) : order z = 1 := by
    have han := residual_analytic g z ((hroots z).mp hz).1
    have he := han.analyticOrderAt_eq_one_of_zero_deriv_ne_zero ((hroots z).mp hz).2 hr
    exact congrArg ENat.toNat he
  have ha_dir (z) (hz : z ∈ roots) (hm : order z = 1) : a z = dir z := by
    have h := halead z hz
    rw [hm] at h
    exact leading_order_eq_derivative_at_simple ((hroots z).mp hz).2
      (residual_analytic g z ((hroots z).mp hz).1).differentiableAt h
  have hregOdd (z) (hz : z ∈ roots) (hr : Reg z) : OddRoot z := by
    change Odd (order z)
    rw [horder z hz hr]
    decide
  let neg (z : ℝ) := OddRoot z ∧ a z < 0
  let pos (z : ℝ) := OddRoot z ∧ 0 < a z
  let sing (z : ℝ) := OddRoot z ∧ ¬ Reg z
  let label (z : ℝ) : Bool × Bool :=
    (if OddRoot z then !decide (0 < a z) else decide (0 < a z), decide (0 < a z))
  let lr := roots.sort.map label
  let cross := crossingDirections lr
  have hl (z) (hz : z ∈ roots) :
      (∀ᶠ w in 𝓝[<] z, (0 < residual g w ↔ (label z).1 = true)) ∧
      (∀ᶠ w in 𝓝[>] z, (0 < residual g w ↔ (label z).2 = true)) := by
    obtain ⟨hl, hr⟩ := local_signs (hane z hz) (halead z hz)
    refine ⟨hl.mono fun w hw => hw.trans ?_, hr.mono fun w hw => by simpa [label] using hw⟩
    rcases Nat.even_or_odd (order z) with he | ho
    · have hpow : (-1 : ℝ) ^ order z = 1 := by simpa using he.neg_pow (1 : ℝ)
      have hn : ¬Odd (order z) := by
        intro ho
        obtain ⟨d, hd⟩ := he
        obtain ⟨k, hk⟩ := ho
        omega
      simp [label, OddRoot, hn, hpow]
    · have hpow : (-1 : ℝ) ^ order z = -1 := by simpa using ho.neg_pow (1 : ℝ)
      simp only [label, OddRoot, ho, hpow, mul_neg, mul_one, Left.neg_pos_iff, ↓reduceIte,
        Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, not_lt]
      exact lt_iff_le_and_ne.trans (and_iff_left (hane z hz))
  have hchain : lr.IsChain (fun u v => u.2 = v.1) :=
    root_signs_chain hc (fun z hz => (residual_analytic g z hz).continuousAt.continuousWithinAt)
      roots.sort (Finset.sortedLT_sort _) (fun z => (Finset.mem_sort (· ≤ ·)).trans (hroots z))
      label (fun z hz => hl z ((Finset.mem_sort (· ≤ ·)).mp hz))
  have hcross (z : ℝ) : (label z).1 ≠ (label z).2 ↔ OddRoot z := by
    by_cases hO : OddRoot z <;> simp [label, hO]
  have hdir (z) (hz : z ∈ roots) :
      ((label z).1 ≠ (label z).2 ∧ (label z).1 = true ↔ neg z) ∧
      ((label z).1 ≠ (label z).2 ∧ (label z).1 = false ↔ pos z) := by
    by_cases hO : OddRoot z
    · have halte : ¬0 < a z ↔ a z < 0 :=
        not_lt.trans (lt_iff_le_and_ne.trans (and_iff_left (hane z hz))).symm
      simp [label, hO, neg, pos, halte]
    · simp [hcross, hO, neg, pos]
  have hclen : cross.length = (roots.filter OddRoot).card := by
    simp only [cross, crossingDirections, lr, List.length_map, List.filter_map,
      ← List.countP_eq_length_filter, sorted_count, Function.comp_def, hcross, decide_eq_true_eq]
  have hnegcount : cross.count true = (roots.filter neg).card := by
    simp only [cross, crossingDirections, lr, List.count, List.countP_map, List.countP_filter,
      List.countP_map, Function.comp_def, sorted_count]
    congr 1
    apply Finset.filter_congr
    intro z hz
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact and_comm.trans (hdir z hz).1
  have hposcount : cross.count false = (roots.filter pos).card := by
    simp only [cross, crossingDirections, lr, List.count, List.countP_map, List.countP_filter,
      List.countP_map, Function.comp_def, sorted_count]
    congr 1
    apply Finset.filter_congr
    intro z hz
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact and_comm.trans (hdir z hz).2
  have hregEq (z) (hz : z ∈ roots) : detAt (physicalField p) (graphState g z 0) ≠ 0 ↔ Reg z := by
    have hz' := ((hroots z).mp hz).1
    rw [graph_det g hz']
    exact ⟨fun h hn => h (by rw [show deriv (residual g) z = 0 from hn, mul_zero]),
      mul_ne_zero (g.block_det_pos _ hz').ne'⟩
  have hposEq (z) (hz : z ∈ roots) : 0 < detAt (physicalField p) (graphState g z 0) ↔
      pos z ∧ Reg z := by
    have hz' := ((hroots z).mp hz).1
    rw [graph_det g hz', mul_pos_iff_of_pos_left (g.block_det_pos _ hz')]
    constructor
    · intro hd
      have hr : Reg z := hd.ne'
      exact ⟨⟨hregOdd z hz hr, ha_dir z hz (horder z hz hr) ▸ hd⟩, hr⟩
    · rintro ⟨⟨_, hb⟩, hr⟩
      rwa [ha_dir z hz (horder z hz hr)] at hb
  have hstabEq (z) (hz : z ∈ roots) :
      graphState g z 0 ∈ positiveAttractors p ↔ neg z := by
    have hz' := (hroots z).mp hz
    by_cases hr : Reg z
    · have hst : IsNondegeneratePosSS21 p (g.x z, g.y z, z) := by
        have hW := mem_graph_equilibrium g hz'.1 hz'.2
        have hw : graphState g z 0 = coord (g.x z, g.y z, z) := by simp [graphState]
        have h0 : f21 p (g.x z, g.y z, z) = (0, 0, 0) := by
          have he := congrArg fromCoords hW.2
          have e0 : fromCoords (0 : Vec) = (0, 0, 0) := rfl
          simpa only [hw, physicalField, fromCoords_coord, e0] using he
        have hd := (hregEq z hz).mpr hr
        rw [physicalField_detAt, hw, fromCoords_coord] at hd
        rw [hw] at hW
        exact ⟨⟨(positive_iff_coord _).mpr hW.1, h0⟩, hd⟩
      have hside := regular_attractor_iff_det_neg D L lin p _ hst
      have hw : graphState g z 0 = coord (g.x z, g.y z, z) := by simp [graphState]
      change AsymptoticallyStableIn (physicalField p) orthant (graphState g z 0) ↔ _
      rw [hw, hside, detJ21_eq_block_mul_residual_deriv g hz'.1]
      rw [show neg z ↔ dir z < 0 from and_iff_right (hregOdd z hz hr) |>.trans
        (by rw [ha_dir z hz (horder z hz hr)])]
      constructor
      · intro hneg
        by_contra! hpos
        exact (not_lt_of_ge (mul_nonneg (g.block_det_pos _ hz'.1).le hpos)) hneg
      · exact mul_neg_of_pos_of_neg (g.block_det_pos _ hz'.1)
    · exact physical_singular_attractor_iff_downward_crossing existence transfer phase
        g hz'.1 hz'.2 (not_ne_iff.mp hr) (hloss z hz'.1 hz'.2) (hane z hz) (halead z hz)
  have hR : (regularPositiveEquilibria p).encard = (roots.filter Reg).card := by
    apply graph_encard_eq g
    intro u
    simp only [Finset.mem_filter, hroots]
    change (u ∈ orthant ∧ physicalField p u = 0 ∧ detAt (physicalField p) u ≠ 0) ↔ _
    rw [← @and_assoc (u ∈ orthant) (physicalField p u = 0), graph_equilibrium_iff g u]
    constructor
    · rintro ⟨⟨hz, hg, he⟩, hd⟩
      have hdu : detAt (physicalField p) (graphState g (u 2) 0) ≠ 0 := by
        intro hz
        exact hd ((congrArg (detAt (physicalField p)) he).trans hz)
      exact ⟨⟨⟨hz, hg⟩, (hregEq _ ((hroots _).mpr ⟨hz, hg⟩)).mp hdu⟩, he⟩
    · rintro ⟨⟨⟨hz, hg⟩, hr⟩, he⟩
      exact ⟨⟨hz, hg, he⟩, he.symm ▸ (hregEq (u 2) ((hroots _).mpr ⟨hz, hg⟩)).mpr hr⟩
  have hS : (positiveAttractors p).encard = (roots.filter neg).card := by
    apply graph_encard_eq g
    intro u
    constructor
    · intro hu
      obtain ⟨hz, hg, he⟩ := (graph_equilibrium_iff g u).mp ⟨hu.1, hu.2.1⟩
      have hzr := (hroots _).mpr ⟨hz, hg⟩
      exact ⟨Finset.mem_filter.mpr ⟨hzr, (hstabEq _ hzr).mp (he ▸ hu)⟩, he⟩
    · rintro ⟨hzf, he⟩
      obtain ⟨hzm, hzn⟩ := Finset.mem_filter.mp hzf
      exact he.symm ▸ (hstabEq _ hzm).mpr hzn
  let U := {u | u ∈ orthant ∧ physicalField p u = 0 ∧ 0 < detAt (physicalField p) u}
  have hU : U.encard = ((roots.filter pos).filter Reg).card := by
    apply graph_encard_eq g
    intro u
    change (u ∈ orthant ∧ physicalField p u = 0 ∧ 0 < detAt (physicalField p) u) ↔ _
    rw [← @and_assoc (u ∈ orthant) (physicalField p u = 0), graph_equilibrium_iff g u]
    constructor
    · rintro ⟨⟨hz, hg, he⟩, hd⟩
      have hzr := (hroots _).mpr ⟨hz, hg⟩
      have h := (hposEq _ hzr).mp (he ▸ hd)
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hzr, h.1⟩, h.2⟩, he⟩
    · rintro ⟨hzf, he⟩
      obtain ⟨hzp, hr⟩ := Finset.mem_filter.mp hzf
      obtain ⟨hzm, hp⟩ := Finset.mem_filter.mp hzp
      have hz := (hroots _).mp hzm
      exact ⟨⟨hz.1, hz.2, he⟩, he.symm ▸ (hposEq _ hzm).mpr ⟨hp, hr⟩⟩
  have hpartition :
      (roots.filter Reg).card + (roots.filter sing).card = (roots.filter OddRoot).card := by
    have he₁ : (roots.filter OddRoot).filter Reg = roots.filter Reg := by
      ext z
      simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hregOdd z h.1 h.2⟩, h.2⟩⟩
    have he₂ : (roots.filter OddRoot).filter (fun z => ¬Reg z) = roots.filter sing := by
      rw [Finset.filter_filter]
    have := Finset.card_filter_add_card_filter_not (s := roots.filter OddRoot) Reg
    rwa [he₁, he₂] at this
  have hcost : (roots.filter Reg).card + 3 * (roots.filter sing).card ≤ 5 := by
    change ∑ z ∈ roots, order z ≤ 5 at hweight
    refine le_trans ?_ hweight
    rw [Finset.card_filter Reg, Finset.card_filter sing, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro z hz
    by_cases hr : Reg z
    · have hs : ¬sing z := fun h => h.2 hr
      simp [hr, hs, horder z hz hr]
    · by_cases hs : sing z
      · have hn : order z ≠ 1 := fun hm => hane z hz ((ha_dir z hz hm).trans (not_ne_iff.mp hr))
        obtain ⟨k, hk⟩ := hs.1
        simp only [hr, hs, ite_true, ite_false, mul_one, zero_add]
        omega
      · simp [hr, hs]
  have hup : (roots.filter pos).card ≤ 2 + (roots.filter sing).card := by
    have hregUp : ((roots.filter pos).filter Reg).card ≤ 2 := by
      have h := StabilityCeilingUniversal.positive_det_encard_le_two sard bkk p
      change U.encard ≤ 2 at h
      rw [hU] at h
      exact_mod_cast h
    have hsUp : ((roots.filter pos).filter (fun z => ¬Reg z)).card ≤ (roots.filter sing).card := by
      apply Finset.card_le_card
      intro z hz
      obtain ⟨hp, hr⟩ := Finset.mem_filter.mp hz
      obtain ⟨hzr, hp'⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hzr, hp'.1, hr⟩
    have := Finset.card_filter_add_card_filter_not (s := roots.filter pos) Reg
    omega
  refine ⟨⟨lr, (roots.filter sing).card, hchain, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [hR, ENat.toNat_natCast]
    exact hpartition.trans hclen.symm
  · rw [hS, ENat.toNat_natCast, hnegcount]
  · rwa [hR, ENat.toNat_natCast]
  · rwa [hposcount]
  · intro hp
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨hzm, hsing⟩ := Finset.mem_filter.mp hz
    have hz' := (hroots _).mp hzm
    have hW := mem_graph_equilibrium g hz'.1 hz'.2
    exact hsing.2 ((hregEq _ hzm).mp (hp _ hW.1 hW.2))

end ZeroOneCRNT.StabilityCeilingGraphTable
