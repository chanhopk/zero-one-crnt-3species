module

public import ZeroOneCRNT.StabilityCeilingCounts
public import ZeroOneCRNT.StabilityCeilingResidual
public import ZeroOneCRNT.LowMixed
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Data.Finset.Sort

set_option linter.style.header false

/-! Derivative signs at consecutive roots of a scalar residual. -/

@[expose] public section

namespace ZeroOneCRNT.StabilityCeilingAlternation

open Filter Set LowMixed StabilityCeilingCounts StabilityCeilingGraph StabilityCeilingResidual
  StabilityCeilingDynamics
open scoped Topology

private theorem simple_root_signs {g : ℝ → ℝ} {a d : ℝ}
    (hd : HasDerivAt g d a) (ha : g a = 0) (hd₀ : d ≠ 0) :
    ∀ᶠ x in 𝓝[≠] a, (a < x → (0 < g x ↔ 0 < d)) ∧ (x < a → (0 < g x ↔ d < 0)) := by
  have hne : ∀ᶠ x in 𝓝[≠] a, x ≠ a := self_mem_nhdsWithin
  have hfact (x : ℝ) (hx : x ≠ a) : g x = slope g a x * (x - a) := by
    rw [slope_def_field, ha, sub_zero, div_mul_cancel₀ _ (sub_ne_zero.mpr hx)]
  rcases lt_or_gt_of_ne hd₀ with hneg | hpos
  · have hs := hd.tendsto_slope.eventually (Iio_mem_nhds hneg)
    filter_upwards [hne, hs] with x hx hs
    change slope g a x < 0 at hs
    rw [hfact x hx]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have hmul := mul_nonpos_of_nonpos_of_nonneg hs.le (sub_nonneg.mpr h.le)
      simp [not_lt_of_ge hneg.le, not_lt_of_ge hmul]
    · simp [hneg, mul_pos_of_neg_of_neg hs (sub_neg.mpr h)]
  · have hs := hd.tendsto_slope.eventually (Ioi_mem_nhds hpos)
    filter_upwards [hne, hs] with x hx hs
    change 0 < slope g a x at hs
    rw [hfact x hx]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · simp [hpos, mul_pos hs (sub_pos.mpr h)]
    · have hmul := mul_nonpos_of_nonneg_of_nonpos hs.le (sub_nonpos.mpr h.le)
      simp [not_lt_of_ge hpos.le, not_lt_of_ge hmul]

/-- Between consecutive simple roots, the residual keeps a single sign.
This forces the derivatives at the two roots to have opposite signs. -/
theorem consecutive_deriv_signs_opposite {g : ℝ → ℝ} {a b dₐ dᵦ : ℝ}
    (hab : a < b) (hc : ContinuousOn g (Icc a b))
    (hza : g a = 0) (hzb : g b = 0) (ha : HasDerivAt g dₐ a) (hb : HasDerivAt g dᵦ b)
    (hda : dₐ ≠ 0) (hdb : dᵦ ≠ 0) (hgap : ∀ x ∈ Ioo a b, g x ≠ 0) :
    (0 < dₐ ↔ dᵦ < 0) := by
  let c := (a + b) / 2
  have hac : a < c := by dsimp [c]; linarith only [hab]
  have hcb : c < b := by dsimp [c]; linarith only [hab]
  have har : 𝓝[>] a ≤ 𝓝[≠] a := nhdsWithin_mono _ (fun _ hx => (show a < _ from hx).ne')
  have hbl : 𝓝[<] b ≤ 𝓝[≠] b := nhdsWithin_mono _ (fun _ hx => (show _ < b from hx).ne)
  have hxa : ∀ᶠ x in 𝓝 a, x < c := Iio_mem_nhds hac
  have hyb : ∀ᶠ y in 𝓝 b, c < y := Ioi_mem_nhds hcb
  have hxE : ∀ᶠ x in 𝓝[>] a, a < x ∧ x < c ∧ (0 < g x ↔ 0 < dₐ) := by
    filter_upwards [self_mem_nhdsWithin, hxa.filter_mono nhdsWithin_le_nhds,
      (simple_root_signs ha hza hda).filter_mono har] with x hx hxc hs
    exact ⟨hx, hxc, hs.1 hx⟩
  have hyE : ∀ᶠ y in 𝓝[<] b, c < y ∧ y < b ∧ (0 < g y ↔ dᵦ < 0) := by
    filter_upwards [hyb.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
      (simple_root_signs hb hzb hdb).filter_mono hbl] with y hy hyb hs
    exact ⟨hy, hyb, hs.2 hyb⟩
  obtain ⟨x, hax, hxc, hsignx⟩ := hxE.exists
  obtain ⟨y, hcy, hyb, hsigny⟩ := hyE.exists
  have hcont : ContinuousOn g (Icc x y) := hc.mono fun _ hh =>
    ⟨hax.le.trans hh.1, hh.2.trans hyb.le⟩
  have hsame := zero_free_interval_sign hax hyb (hxc.trans hcy).le hcont hgap
  exact hsignx.symm.trans (hsame.trans hsigny)

/-- Over an interval, the complete sorted list of simple zeros alternates in
the signs of its derivatives. -/
theorem derivative_signs_alternate {I : Set ℝ} (hI : OrdConnected I) {g : ℝ → ℝ}
    (hc : ContinuousOn g I) (roots : List ℝ) (hsort : roots.SortedLT)
    (hroot : ∀ z, z ∈ roots ↔ z ∈ I ∧ g z = 0)
    (hsimple : ∀ z ∈ roots, HasDerivAt g (deriv g z) z ∧ deriv g z ≠ 0) :
    (roots.map fun z => decide (deriv g z < 0)).IsChain (· ≠ ·) := by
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
  have hgap : ∀ x ∈ Ioo a b, g x ≠ 0 := by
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
  have h₁ := hsimple a haMem
  have h₂ := hsimple b hbMem
  have hor := consecutive_deriv_signs_opposite hab (hc.mono habI)
    haI.2 hbI.2 h₁.1 h₂.1 h₁.2 h₂.2 hgap
  change decide (deriv g a < 0) ≠ decide (deriv g b < 0)
  rcases lt_or_gt_of_ne h₁.2 with han | hap
  · simp [han, not_lt_of_ge (le_of_not_gt fun h => (not_lt_of_ge han.le) (hor.mpr h))]
  · simp [not_lt_of_ge hap.le, hor.mp hap]

private theorem bool_counts_add_length (xs : List Bool) :
    xs.count true + xs.count false = xs.length := by
  induction xs with
  | nil => rfl
  | cons b bs ih => cases b <;> simp <;> omega

private theorem down_card_eq_count (roots : Finset ℝ) (g : ℝ → ℝ) :
    ((roots.sort).map fun z => decide (deriv g z < 0)).count true =
      (roots.filter fun z => deriv g z < 0).card := by
  have hn := (Finset.sort_nodup roots (· ≤ ·)).card_eq_countP (P := fun z => deriv g z < 0)
  rw [Finset.sort_toFinset] at hn
  simpa [List.count, List.countP_map, Function.comp_def] using hn.symm

private theorem sign_filter_cards_add (roots : Finset ℝ) (d : ℝ → ℝ)
    (hne : ∀ z ∈ roots, d z ≠ 0) :
    (roots.filter fun z => d z < 0).card + (roots.filter fun z => 0 < d z).card =
      roots.card := by
  have hpart := Finset.card_filter_add_card_filter_not (s := roots) (fun z => d z < 0)
  have hfilter : (roots.filter fun z => ¬d z < 0) = roots.filter (fun z => 0 < d z) := by
    apply Finset.filter_congr
    intro z hz
    exact not_lt.trans (lt_iff_le_and_ne.trans (and_iff_left (hne z hz).symm)).symm
  rwa [hfilter] at hpart

/-- For the complete finite set of simple scalar zeros on a connected
interval, at most half rounded up are downward crossings. -/
theorem twice_down_crossings_le_card_add_one {I : Set ℝ} (hI : OrdConnected I)
    {g : ℝ → ℝ} (hc : ContinuousOn g I) (roots : Finset ℝ)
    (hroot : ∀ z, z ∈ roots ↔ z ∈ I ∧ g z = 0)
    (hsimple : ∀ z ∈ roots, HasDerivAt g (deriv g z) z ∧ deriv g z ≠ 0) :
    2 * (roots.filter fun z => deriv g z < 0).card ≤ roots.card + 1 := by
  classical
  let L := roots.sort
  let signs := L.map fun z => decide (deriv g z < 0)
  have hmem (z : ℝ) : z ∈ L ↔ z ∈ roots := by
    rw [← List.mem_toFinset, show L.toFinset = roots from Finset.sort_toFinset roots _]
  have hchain : signs.IsChain (· ≠ ·) := derivative_signs_alternate hI hc L
    (Finset.sortedLT_sort roots) (fun z => (hmem z).trans (hroot z))
    (fun z hz => hsimple z ((hmem z).mp hz))
  have hsigncard : signs.count true = (roots.filter fun z => deriv g z < 0).card :=
    down_card_eq_count roots g
  have hlength : signs.length = roots.card := by simp [signs, L]
  have hcount := bool_counts_add_length signs
  have hbal := (alternating_count_balance signs hchain).1
  omega

private theorem count_eq_of_head_down_last_up : ∀ (signs : List Bool),
    signs.IsChain (· ≠ ·) → signs.head? ≠ some false → signs.getLast? ≠ some true →
    signs.count true = signs.count false
  | [], _, _, _ => rfl
  | [b], _, hf, hl => by cases b <;> simp_all
  | false :: _ :: _, _, hf, _ => by simp at hf
  | true :: true :: _, h, _, _ => by simp [List.isChain_cons_cons] at h
  | [true, false], _, _, _ => rfl
  | true :: false :: a :: rest, hc, _, hl => by
    have htail := hc.tail.tail
    have ha : a = true := by cases a <;> simp_all [List.isChain_cons_cons]
    subst a
    have he := count_eq_of_head_down_last_up (true :: rest) htail (by simp)
      (by simpa only [List.getLast?_cons_cons] using hl)
    simp [he]

private theorem derivative_neg_of_positive_before {g : ℝ → ℝ} {a l d : ℝ}
    (hla : l < a) (hgl : 0 < g l) (hga : g a = 0) (hd : HasDerivAt g d a) (hd₀ : d ≠ 0)
    (hc : ContinuousOn g (Icc l a)) (hnz : ∀ z ∈ Ioo l a, g z ≠ 0) : d < 0 := by
  have hlim : 𝓝[<] a ≤ 𝓝[≠] a := nhdsWithin_mono _ (fun _ hx => (show _ < a from hx).ne)
  have hlnear : ∀ᶠ z in 𝓝 a, l < z := Ioi_mem_nhds hla
  have hev : ∀ᶠ z in 𝓝[<] a, l < z ∧ z < a ∧ (0 < g z ↔ d < 0) := by
    filter_upwards [hlnear.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
      (simple_root_signs hd hga hd₀).filter_mono hlim] with z h₁ h₂ h₃
    exact ⟨h₁, h₂, h₃.2 h₂⟩
  obtain ⟨z, hlz, hza, hs⟩ := hev.exists
  apply hs.mp
  by_contra! h
  obtain ⟨v, hv, he⟩ := intermediate_value_Icc' hlz.le
    (hc.mono fun _ hu => ⟨hu.1, hu.2.trans hza.le⟩) (show 0 ∈ Icc (g z) (g l) from ⟨h, hgl.le⟩)
  rcases eq_or_lt_of_le hv.1 with hvl | hvl
  · exact hgl.ne' (hvl ▸ he)
  · exact hnz v ⟨hvl, hv.2.trans_lt hza⟩ he

private theorem derivative_pos_of_positive_after {g : ℝ → ℝ} {a r d : ℝ}
    (har : a < r) (hgr : 0 < g r) (hga : g a = 0) (hd : HasDerivAt g d a) (hd₀ : d ≠ 0)
    (hc : ContinuousOn g (Icc a r)) (hnz : ∀ z ∈ Ioo a r, g z ≠ 0) : 0 < d := by
  have hlim : 𝓝[>] a ≤ 𝓝[≠] a := nhdsWithin_mono _ (fun _ hx => (show a < _ from hx).ne')
  have hrnear : ∀ᶠ z in 𝓝 a, z < r := Iio_mem_nhds har
  have hev : ∀ᶠ z in 𝓝[>] a, a < z ∧ z < r ∧ (0 < g z ↔ 0 < d) := by
    filter_upwards [self_mem_nhdsWithin, hrnear.filter_mono nhdsWithin_le_nhds,
      (simple_root_signs hd hga hd₀).filter_mono hlim] with z h₁ h₂ h₃
    exact ⟨h₁, h₂, h₃.1 h₁⟩
  obtain ⟨z, haz, hzr, hs⟩ := hev.exists
  apply hs.mp
  by_contra! h
  obtain ⟨v, hv, he⟩ := intermediate_value_Icc hzr.le
    (hc.mono fun _ hu => ⟨haz.le.trans hu.1, hu.2⟩) (show 0 ∈ Icc (g z) (g r) from ⟨h, hgr.le⟩)
  rcases eq_or_lt_of_le hv.2 with hvr | hvr
  · exact hgr.ne' (hvr.symm ▸ he)
  · exact hnz v ⟨haz.trans_le hv.1, hvr⟩ he

/-- When the residual is positive both before and after its complete set of
simple roots, the number of downward crossings equals the number upward. -/
theorem twice_down_eq_card_of_positive_ends {I : Set ℝ} (hI : OrdConnected I)
    {g : ℝ → ℝ} (hc : ContinuousOn g I) (roots : Finset ℝ)
    (hroot : ∀ z, z ∈ roots ↔ z ∈ I ∧ g z = 0)
    (hsimple : ∀ z ∈ roots, HasDerivAt g (deriv g z) z ∧ deriv g z ≠ 0)
    {l r : ℝ} (hl : l ∈ I) (hr : r ∈ I) (hgl : 0 < g l) (hgr : 0 < g r)
    (hends : ∀ z ∈ roots, l < z ∧ z < r) :
    2 * (roots.filter fun z => deriv g z < 0).card = roots.card := by
  classical
  by_cases hne : roots.Nonempty
  · let m := roots.min' hne
    let M := roots.max' hne
    have hm := roots.min'_mem hne
    have hM := roots.max'_mem hne
    have hmI := (hroot m).mp hm
    have hMI := (hroot M).mp hM
    have hleft := derivative_neg_of_positive_before (hends m hm).1 hgl hmI.2
      (hsimple m hm).1 (hsimple m hm).2 (hc.mono (hI.out hl hmI.1)) (by
        intro z hz he
        have hzI := hI.out hl hmI.1 ⟨hz.1.le, hz.2.le⟩
        exact (not_lt_of_ge (roots.min'_le z ((hroot z).mpr ⟨hzI, he⟩))) hz.2)
    have hright := derivative_pos_of_positive_after (hends M hM).2 hgr hMI.2
      (hsimple M hM).1 (hsimple M hM).2 (hc.mono (hI.out hMI.1 hr)) (by
        intro z hz he
        have hzI := hI.out hMI.1 hr ⟨hz.1.le, hz.2.le⟩
        exact (not_lt_of_ge (roots.le_max' z ((hroot z).mpr ⟨hzI, he⟩))) hz.1)
    let signs := roots.sort.map fun z => decide (deriv g z < 0)
    have hchain : signs.IsChain (· ≠ ·) := derivative_signs_alternate hI hc _
      (Finset.sortedLT_sort _) (fun z => (Finset.mem_sort (· ≤ ·)).trans (hroot z))
      (fun z hz => hsimple z ((Finset.mem_sort (· ≤ ·)).mp hz))
    have hfirst : signs.head? = some true := by
      rw [show signs.head? = Option.map (fun z => decide (deriv g z < 0)) roots.sort.head?
        from List.head?_map, List.head?_eq_getElem?, List.getElem?_eq_getElem,
        ← Finset.min'_eq_sorted_zero (h := hne)]
      · simp [m, hleft]
      · simp [Finset.card_pos.mpr hne]
    have hlast : signs.getLast? = some false := by
      rw [show signs.getLast? = Option.map (fun z => decide (deriv g z < 0)) roots.sort.getLast?
        from List.getLast?_map, List.getLast?_eq_getElem?, List.getElem?_eq_getElem,
        ← Finset.max'_eq_sorted_last (h := hne)]
      · simp [M, not_lt_of_ge hright.le]
      · rw [Finset.length_sort]
        exact Nat.sub_lt (Finset.card_pos.mpr hne) zero_lt_one
    have hcount := count_eq_of_head_down_last_up signs hchain (by simp [hfirst]) (by simp [hlast])
    have hlen : signs.length = roots.card := by simp [signs]
    have hbalance := bool_counts_add_length signs
    have hcard : signs.count true = (roots.filter fun z => deriv g z < 0).card :=
      down_card_eq_count roots g
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hne]

/-- A positive value before every simple root forces each upward crossing to
be preceded by a distinct downward crossing. -/
theorem twice_up_crossings_le_card_of_positive_left {I : Set ℝ} (hI : OrdConnected I)
    {g : ℝ → ℝ} (hc : ContinuousOn g I) (roots : Finset ℝ)
    (hroot : ∀ z, z ∈ roots ↔ z ∈ I ∧ g z = 0)
    (hsimple : ∀ z ∈ roots, HasDerivAt g (deriv g z) z ∧ deriv g z ≠ 0)
    {l : ℝ} (hl : l ∈ I) (hgl : 0 < g l) (hbefore : ∀ z ∈ roots, l < z) :
    2 * (roots.filter fun z => 0 < deriv g z).card ≤ roots.card := by
  classical
  by_cases hne : roots.Nonempty
  · let m := roots.min' hne
    have hm := roots.min'_mem hne
    have hmI := (hroot m).mp hm
    have hleft := derivative_neg_of_positive_before (hbefore m hm) hgl hmI.2
      (hsimple m hm).1 (hsimple m hm).2 (hc.mono (hI.out hl hmI.1)) (by
        intro z hz he
        have hzI := hI.out hl hmI.1 ⟨hz.1.le, hz.2.le⟩
        exact (not_lt_of_ge (roots.min'_le z ((hroot z).mpr ⟨hzI, he⟩))) hz.2)
    let signs := roots.sort.map fun z => decide (deriv g z < 0)
    have hchain : signs.IsChain (· ≠ ·) := derivative_signs_alternate hI hc _
      (Finset.sortedLT_sort _) (fun z => (Finset.mem_sort (· ≤ ·)).trans (hroot z))
      (fun z hz => hsimple z ((Finset.mem_sort (· ≤ ·)).mp hz))
    have hfirst : signs.head? = some true := by
      rw [show signs.head? = Option.map (fun z => decide (deriv g z < 0)) roots.sort.head?
        from List.head?_map, List.head?_eq_getElem?, List.getElem?_eq_getElem,
        ← Finset.min'_eq_sorted_zero (h := hne)]
      · simp [m, hleft]
      · simp [Finset.card_pos.mpr hne]
    have hprefix : (false :: signs).IsChain (· ≠ ·) := by
      cases he : signs with
      | nil => simp
      | cons b rest =>
        rw [he] at hfirst hchain
        have hb : b = true := by simpa using hfirst
        subst b
        simpa [List.isChain_cons_cons] using hchain
    have hbalance := (alternating_count_balance _ hprefix).2
    have htotal := bool_counts_add_length signs
    have hlen : signs.length = roots.card := by simp [signs]
    have hdown : signs.count true = (roots.filter fun z => deriv g z < 0).card :=
      down_card_eq_count roots g
    have hpart := sign_filter_cards_add roots (deriv g) (fun z hz => (hsimple z hz).2)
    simp at hbalance
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hne]

/-- The seven-monomial bound, specialized to an all-regular positive equilibrium set. -/
theorem regular_positive_root_count (bkk : SevenMonomialBound) (p : Coeff21)
    (hreg : ∀ u ∈ orthant, physicalField p u = 0 → detAt (physicalField p) u ≠ 0) :
    {u | u ∈ orthant ∧ physicalField p u = 0}.encard ≤ 5 := by
  have hbound := bkk (signed p) (physicalField p) (fun u i => by
    rw [physicalField, f21, coord_fromCoords])
  have hsub : {u | u ∈ orthant ∧ physicalField p u = 0} ⊆
      {u | physicalField p u = 0 ∧ Torus u ∧ detAt (physicalField p) u ≠ 0} :=
    fun u hu => ⟨hu.2, fun i => (hu.1 i).ne', hreg u hu.1 hu.2⟩
  exact (Set.encard_le_encard hsub).trans hbound

private def directedSign (down : Bool) (d : ℝ) : Prop := if down then d < 0 else 0 < d

private noncomputable instance (down : Bool) (d : ℝ) : Decidable (directedSign down d) := by
  cases down <;> unfold directedSign <;> infer_instance

private theorem directedSign_mul_iff {down : Bool} {b d : ℝ} (hb : 0 < b) :
    directedSign down (b * d) ↔ directedSign down d := by
  cases down
  · simp [directedSign, hb]
  · simp [directedSign, mul_neg_iff, hb, hb.not_gt]

private theorem regular_graph_counts (bkk : SevenMonomialBound) (p : Coeff21)
    (g : PositiveGraph p)
    (hreg : ∀ u ∈ orthant, physicalField p u = 0 → detAt (physicalField p) u ≠ 0) :
    ∃ roots : Finset ℝ, ContinuousOn (residual g) g.domain ∧
      (∀ z, z ∈ roots ↔ z ∈ g.domain ∧ residual g z = 0) ∧
      (∀ z ∈ roots, HasDerivAt (residual g) (deriv (residual g) z) z ∧
        deriv (residual g) z ≠ 0) ∧ roots.card ≤ 5 ∧
      {u | u ∈ orthant ∧ physicalField p u = 0}.encard = roots.card ∧
      ∀ down : Bool, {u | u ∈ orthant ∧ physicalField p u = 0 ∧
        directedSign down (detAt (physicalField p) u)}.encard =
          (roots.filter fun z => directedSign down (deriv (residual g) z)).card := by
  classical
  let E := {u | u ∈ orthant ∧ physicalField p u = 0}
  have hE := regular_positive_root_count bkk p hreg
  have hEf : E.Finite := Set.finite_of_encard_le_coe hE
  let roots := hEf.toFinset.image (fun u => u (2 : Species))
  have hagree (u : Vec) (hu : u ∈ E) : u 2 ∈ g.domain ∧ u 0 = g.x (u 2) ∧ u 1 = g.y (u 2) := by
    refine (g.positive_pair_iff (u 2) (u 0) (u 1)).mp ⟨hu.1 2, hu.1 0, hu.1 1, ?_, ?_⟩
    · exact congrFun hu.2 0
    · exact congrFun hu.2 1
  have heq (u : Vec) (hu : u ∈ E) : residual g (u 2) = 0 := by
    obtain ⟨_, hx, hy⟩ := hagree u hu
    have hz := congrFun hu.2 2
    change coord (f21 p (u 0, u 1, u 2)) 2 = 0 at hz
    simpa only [hx, hy, StabilityCeilingResidual.residual] using hz
  let w := fun z => coord (g.x z, g.y z, z)
  have hw (z : ℝ) (hz : z ∈ g.domain) (hzero : residual g z = 0) : w z ∈ E := by
    obtain ⟨hzp, hxp, hyp⟩ := g.positive_of_mem z hz
    have hp := (g.positive_pair_iff z (g.x z) (g.y z)).mpr ⟨hz, rfl, rfl⟩
    refine ⟨(positive_iff_coord _).mp ⟨hxp, hyp, hzp⟩, ?_⟩
    unfold physicalField w
    rw [fromCoords_coord]
    funext i
    fin_cases i
    · exact hp.2.2.2.1
    · exact hp.2.2.2.2
    · exact hzero
  have hwz (z : ℝ) : w z 2 = z := rfl
  have hroot (z : ℝ) : z ∈ roots ↔ z ∈ g.domain ∧ residual g z = 0 := by
    constructor
    · intro hz
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
      have hu' := hEf.mem_toFinset.mp hu
      exact ⟨(hagree u hu').1, heq u hu'⟩
    · rintro ⟨hz, he⟩
      exact Finset.mem_image.mpr ⟨w z, hEf.mem_toFinset.mpr (hw z hz he), hwz z⟩
  have hw_diff (z : ℝ) (hz : z ∈ g.domain) : DifferentiableAt ℝ w z := by
    apply differentiableAt_pi.mpr
    intro i
    fin_cases i
    · exact (g.x_analytic z hz).differentiableAt
    · exact (g.y_analytic z hz).differentiableAt
    · exact differentiableAt_id
  have hres (z : ℝ) (hz : z ∈ g.domain) : DifferentiableAt ℝ (residual g) z := by
    have hwf := ((physicalField_smooth p).differentiable (by simp) (w z)).comp z (hw_diff z hz)
    have hcoord := (differentiableAt_pi.mp hwf) 2
    change DifferentiableAt ℝ (fun t => coord (f21 p (g.x t, g.y t, t)) 2) z
    simpa only [Function.comp_def, w, physicalField, fromCoords_coord] using hcoord
  have hsimple (z : ℝ) (hz : z ∈ roots) :
      HasDerivAt (residual g) (deriv (residual g) z) z ∧ deriv (residual g) z ≠ 0 := by
    obtain ⟨hzg, hz₀⟩ := (hroot z).mp hz
    refine ⟨(hres z hzg).hasDerivAt, ?_⟩
    intro he
    have hw' := hw z hzg hz₀
    have hne := hreg (w z) hw'.1 hw'.2
    rw [physicalField_detAt, show fromCoords (w z) = (g.x z, g.y z, z) from rfl,
      detJ21_eq_block_mul_residual_deriv g hzg, he, mul_zero] at hne
    exact hne rfl
  have hN : roots.card ≤ 5 := by
    have hN' : hEf.toFinset.card ≤ 5 := by
      rw [hEf.encard_eq_coe_toFinset_card] at hE
      exact_mod_cast hE
    exact Finset.card_image_le.trans hN'
  have hinj : InjOn (fun (u : Vec) => u (2 : Species)) E := by
    intro u hu v hv hz
    obtain ⟨_, hx, hy⟩ := hagree u hu
    obtain ⟨_, hx', hy'⟩ := hagree v hv
    funext i
    fin_cases i
    · exact hx.trans ((congrArg g.x hz).trans hx'.symm)
    · exact hy.trans ((congrArg g.y hz).trans hy'.symm)
    · exact hz
  refine ⟨roots, fun z hz => (hres z hz).continuousAt.continuousWithinAt, hroot, hsimple, hN,
    ?_, ?_⟩
  · rw [hEf.encard_eq_coe_toFinset_card, show roots.card = hEf.toFinset.card from
      Finset.card_image_of_injOn (fun _ hu _ hv he =>
        hinj (hEf.mem_toFinset.mp hu) (hEf.mem_toFinset.mp hv) he)]
  intro down
  let T := {u | u ∈ orthant ∧ physicalField p u = 0 ∧
    directedSign down (detAt (physicalField p) u)}
  let selected := roots.filter fun z => directedSign down (deriv (residual g) z)
  have hdet (u : Vec) (hu : u ∈ E) :
      directedSign down (detAt (physicalField p) u) ↔
        directedSign down (deriv (residual g) (u 2)) := by
    obtain ⟨hzg, hx, hy⟩ := hagree u hu
    rw [physicalField_detAt, show fromCoords u = (g.x (u 2), g.y (u 2), u 2) from by
      dsimp [fromCoords]; rw [← hx, ← hy], detJ21_eq_block_mul_residual_deriv g hzg]
    exact directedSign_mul_iff (g.block_det_pos _ hzg)
  change T.encard = selected.card
  rw [← Set.encard_coe_eq_coe_finsetCard]
  apply le_antisymm
  · apply Set.encard_le_encard_of_injOn (f := fun u => u (2 : Species))
    · intro u hu
      have huE : u ∈ E := ⟨hu.1, hu.2.1⟩
      exact Finset.mem_filter.mpr ⟨(hroot _).mpr ⟨(hagree u huE).1, heq u huE⟩,
        (hdet u huE).mp hu.2.2⟩
    · exact hinj.mono (show T ⊆ E from fun _ hu => ⟨hu.1, hu.2.1⟩)
  · apply Set.encard_le_encard_of_injOn (f := w)
    · intro z hz
      obtain ⟨hzr, hd⟩ := Finset.mem_filter.mp hz
      obtain ⟨hzg, hzero⟩ := (hroot z).mp hzr
      have hu := hw z hzg hzero
      exact ⟨hu.1, hu.2, (hdet (w z) hu).mpr (by rwa [hwz])⟩
    · exact fun x _ y _ h => (hwz x).symm.trans ((congrArg (fun u : Vec => u 2) h).trans (hwz y))

private theorem regular_graph_det_encard_le (bkk : SevenMonomialBound) (p : Coeff21)
    (g : PositiveGraph p)
    (hreg : ∀ u ∈ orthant, physicalField p u = 0 → detAt (physicalField p) u ≠ 0)
    (down : Bool) {cap : ℕ} (hcount : ContinuousOn (residual g) g.domain → ∀ roots : Finset ℝ,
      (∀ z, z ∈ roots ↔ z ∈ g.domain ∧ residual g z = 0) →
      (∀ z ∈ roots, HasDerivAt (residual g) (deriv (residual g) z) z ∧
        deriv (residual g) z ≠ 0) → roots.card ≤ 5 →
      (roots.filter fun z => directedSign down (deriv (residual g) z)).card ≤ cap) :
    {u | u ∈ orthant ∧ physicalField p u = 0 ∧
      directedSign down (detAt (physicalField p) u)}.encard ≤ cap := by
  obtain ⟨roots, hc, hroot, hsimple, hN, _, hdet⟩ := regular_graph_counts bkk p g hreg
  rw [hdet down]
  exact_mod_cast hcount hc roots hroot hsimple hN

/-- The complete list of crossing directions of an all-regular connected graph
counts precisely its physical positive equilibria and each determinant sign. -/
theorem regular_graph_crossing_counts (bkk : SevenMonomialBound) (p : Coeff21)
    (g : PositiveGraph p) (hg : OrdConnected g.domain)
    (hreg : ∀ u ∈ orthant, physicalField p u = 0 → detAt (physicalField p) u ≠ 0) :
    ∃ directions : List Bool, directions.IsChain (· ≠ ·) ∧ directions.length ≤ 5 ∧
      {u | u ∈ orthant ∧ physicalField p u = 0}.encard = directions.length ∧
      {u | u ∈ orthant ∧ physicalField p u = 0 ∧
        detAt (physicalField p) u < 0}.encard = directions.count true ∧
      {u | u ∈ orthant ∧ physicalField p u = 0 ∧
        0 < detAt (physicalField p) u}.encard = directions.count false := by
  obtain ⟨roots, hc, hroot, hsimple, hN, hcard, hdet⟩ := regular_graph_counts bkk p g hreg
  let signs := roots.sort.map fun z => decide (deriv (residual g) z < 0)
  have hchain : signs.IsChain (· ≠ ·) := derivative_signs_alternate hg hc _
    (Finset.sortedLT_sort _) (fun z => (Finset.mem_sort (· ≤ ·)).trans (hroot z))
    (fun z hz => hsimple z ((Finset.mem_sort (· ≤ ·)).mp hz))
  have hlen : signs.length = roots.card := by simp [signs]
  have hdown : signs.count true = (roots.filter fun z => deriv (residual g) z < 0).card :=
    down_card_eq_count roots (residual g)
  have hpart := sign_filter_cards_add roots (deriv (residual g)) (fun z hz => (hsimple z hz).2)
  have htotal := bool_counts_add_length signs
  have hup : signs.count false = (roots.filter fun z => 0 < deriv (residual g) z).card := by omega
  refine ⟨signs, hchain, hlen.trans_le hN, by rwa [hlen], ?_, ?_⟩
  · rw [hdown]
    rw [show {u | u ∈ orthant ∧ physicalField p u = 0 ∧ detAt (physicalField p) u < 0} =
      {u | u ∈ orthant ∧ physicalField p u = 0 ∧
        directedSign true (detAt (physicalField p) u)} from rfl, hdet true]
    exact congrArg (fun t : Finset ℝ => (t.card : ℕ∞)) (Finset.filter_congr (fun _ _ => Iff.rfl))
  · rw [hup]
    rw [show {u | u ∈ orthant ∧ physicalField p u = 0 ∧ 0 < detAt (physicalField p) u} =
      {u | u ∈ orthant ∧ physicalField p u = 0 ∧
        directedSign false (detAt (physicalField p) u)} from rfl, hdet false]
    exact congrArg (fun t : Finset ℝ => (t.card : ℕ∞)) (Finset.filter_congr (fun _ _ => Iff.rfl))

/-- The physical negative-determinant count on a connected graph with
regular equilibria, conditional on the seven-monomial bound. -/
theorem regular_graph_negative_det_encard_le_three (bkk : SevenMonomialBound) (p : Coeff21)
    (g : PositiveGraph p) (hg : OrdConnected g.domain)
    (hreg : ∀ u ∈ orthant, physicalField p u = 0 → detAt (physicalField p) u ≠ 0) :
    {u | u ∈ orthant ∧ physicalField p u = 0 ∧ detAt (physicalField p) u < 0}.encard ≤ 3 := by
  apply regular_graph_det_encard_le bkk p g hreg true (cap := 3)
  intro hc roots hroot hsimple hN
  rw [show (roots.filter fun z => directedSign true (deriv (residual g) z)) =
    roots.filter (fun z => deriv (residual g) z < 0) from
      Finset.filter_congr (fun _ _ => Iff.rfl)]
  have hneg := twice_down_crossings_le_card_add_one hg hc roots hroot hsimple
  omega

/-- On the full positive graph with positive residual at both ends, the
regular negative-determinant count is at most two. -/
theorem regular_graph_negative_det_encard_le_two_of_positive_ends (bkk : SevenMonomialBound)
    (p : Coeff21) (g : PositiveGraph p) (haxis : g.domain = Ioi 0)
    (hreg : ∀ u ∈ orthant, physicalField p u = 0 → detAt (physicalField p) u ≠ 0)
    (hleft : ∀ᶠ z in 𝓝[>] (0 : ℝ), 0 < residual g z)
    (hright : ∀ᶠ z in atTop, 0 < residual g z) :
    {u | u ∈ orthant ∧ physicalField p u = 0 ∧ detAt (physicalField p) u < 0}.encard ≤ 2 := by
  apply regular_graph_det_encard_le bkk p g hreg true (cap := 2)
  intro hc roots hroot hsimple hN
  rw [show (roots.filter fun z => directedSign true (deriv (residual g) z)) =
    roots.filter (fun z => deriv (residual g) z < 0) from
      Finset.filter_congr (fun _ _ => Iff.rfl)]
  by_cases hne : roots.Nonempty
  · have hmin : 0 < roots.min' hne := by
      have h := ((hroot _).mp (roots.min'_mem hne)).1
      rwa [haxis] at h
    have hm : ∀ᶠ z in 𝓝 (0 : ℝ), z < roots.min' hne := Iio_mem_nhds hmin
    have hl : ∀ᶠ z in 𝓝[>] (0 : ℝ),
        0 < z ∧ z < roots.min' hne ∧ 0 < residual g z := by
      filter_upwards [self_mem_nhdsWithin, hm.filter_mono nhdsWithin_le_nhds, hleft]
        with z hz hlt hp
      exact ⟨hz, hlt, hp⟩
    have hr : ∀ᶠ z in atTop, 0 < z ∧ roots.max' hne < z ∧ 0 < residual g z := by
      filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_gt_atTop (roots.max' hne), hright]
        with z hz hlt hp
      exact ⟨hz, hlt, hp⟩
    obtain ⟨l, hl₀, hlt, hgl⟩ := hl.exists
    obtain ⟨r, hr₀, hrt, hgr⟩ := hr.exists
    have hend (z : ℝ) (hz : z ∈ roots) : l < z ∧ z < r :=
      ⟨hlt.trans_le (roots.min'_le z hz), (roots.le_max' z hz).trans_lt hrt⟩
    have he := twice_down_eq_card_of_positive_ends (haxis ▸ inferInstanceAs (OrdConnected (Ioi 0)))
      hc roots hroot hsimple (haxis ▸ hl₀) (haxis ▸ hr₀) hgl hgr hend
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hne]

/-- On the full positive graph with positive residual near zero, the regular
positive-determinant count is at most two. -/
theorem regular_graph_positive_det_encard_le_two (bkk : SevenMonomialBound)
    (p : Coeff21) (g : PositiveGraph p) (haxis : g.domain = Ioi 0)
    (hreg : ∀ u ∈ orthant, physicalField p u = 0 → detAt (physicalField p) u ≠ 0)
    (hleft : ∀ᶠ z in 𝓝[>] (0 : ℝ), 0 < residual g z) :
    {u | u ∈ orthant ∧ physicalField p u = 0 ∧ 0 < detAt (physicalField p) u}.encard ≤ 2 := by
  apply regular_graph_det_encard_le bkk p g hreg false (cap := 2)
  intro hc roots hroot hsimple hN
  rw [show (roots.filter fun z => directedSign false (deriv (residual g) z)) =
    roots.filter (fun z => 0 < deriv (residual g) z) from
      Finset.filter_congr (fun _ _ => Iff.rfl)]
  by_cases hne : roots.Nonempty
  · have hmin : 0 < roots.min' hne := by
      have h := ((hroot _).mp (roots.min'_mem hne)).1
      rwa [haxis] at h
    have hm : ∀ᶠ z in 𝓝 (0 : ℝ), z < roots.min' hne := Iio_mem_nhds hmin
    have hl : ∀ᶠ z in 𝓝[>] (0 : ℝ),
        0 < z ∧ z < roots.min' hne ∧ 0 < residual g z := by
      filter_upwards [self_mem_nhdsWithin, hm.filter_mono nhdsWithin_le_nhds, hleft]
        with z hz hlt hp
      exact ⟨hz, hlt, hp⟩
    obtain ⟨l, hl₀, hlt, hgl⟩ := hl.exists
    have hcard := twice_up_crossings_le_card_of_positive_left
      (haxis ▸ inferInstanceAs (OrdConnected (Ioi 0))) hc roots hroot hsimple
      (haxis ▸ hl₀) hgl (fun z hz => hlt.trans_le (roots.min'_le z hz))
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hne]

end ZeroOneCRNT.StabilityCeilingAlternation
