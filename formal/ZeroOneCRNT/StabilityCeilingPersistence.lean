module

public import ZeroOneCRNT.StabilityCeilingFlowIndex

set_option linter.style.header false

/-! Picking distinct negative-determinant roots near finitely many attractors. -/

@[expose] public section

namespace ZeroOneCRNT.StabilityCeilingPersistence

open Filter Set Metric LowMixed StabilityCeilingDynamics StabilityCeilingFlow
  StabilityCeilingDegree StabilityCeilingFlowIndex
open scoped Topology

variable {P : Type*} [TopologicalSpace P]

private theorem eventually_boundary_close {U : Set Vec} (hc : IsCompact (frontier U))
    (F : P × Vec → Vec) (hF : Continuous F) (q₀ : P)
    (hnz : ∀ x ∈ frontier U, F (q₀, x) ≠ 0) :
    ∀ᶠ q in 𝓝 q₀, ∀ x ∈ frontier U, ‖F (q, x) - F (q₀, x)‖ < ‖F (q₀, x)‖ := by
  apply hc.eventually_forall_of_forall_eventually
  intro x hx
  have hbase : Continuous (fun a : P × Vec => F (q₀, a.2)) :=
    hF.comp (continuous_const.prodMk continuous_snd)
  have ho := isOpen_lt (hF.sub hbase).norm hbase.norm
  exact ho.mem_nhds (show ‖F (q₀, x) - F (q₀, x)‖ < ‖F (q₀, x)‖ from by
    rw [sub_self, norm_zero]
    exact norm_pos_iff.mpr (hnz x hx))

/-- For sufficiently small regular perturbations, every chosen attractor
contributes a distinct negative-determinant root inside the state domain. -/
theorem eventually_persist_attractors (D : DegreeFacts) (L : LocalFlowExistence)
    {U : Set Vec} (hU : IsOpen U) (F : P × Vec → Vec) (hF : Continuous F)
    (q₀ : P) (h₀ : ContDiff ℝ 1 (fun x => F (q₀, x))) (s : Finset Vec)
    (hs : ∀ x ∈ s, AsymptoticallyStableIn (fun x => F (q₀, x)) U x) :
    ∀ᶠ q in 𝓝 q₀, ContDiff ℝ 1 (fun x => F (q, x)) →
      (∀ x ∈ U, F (q, x) = 0 → detAt (fun x => F (q, x)) x ≠ 0) →
      {x | x ∈ U ∧ F (q, x) = 0}.Finite →
      ∃ ψ : s → Vec, Function.Injective ψ ∧
        ∀ x, ψ x ∈ U ∧ F (q, ψ x) = 0 ∧ detAt (fun x => F (q, x)) (ψ x) < 0 := by
  classical
  let F₀ := fun x => F (q₀, x)
  have hex (x : s) : ∃ r > 0, ball (x : Vec) r ⊆ U ∧
      (∀ y : s, y ≠ x → 2 * r ≤ dist (y : Vec) x) ∧
      D.degree F₀ (ball (x : Vec) r) = -1 ∧
      ∀ y ∈ frontier (ball (x : Vec) r), F₀ y ≠ 0 := by
    have hx := hs x x.2
    obtain ⟨d, hd, hdeg⟩ := has_local_degree_neg_one D L hU h₀ hx
    obtain ⟨e, he, hnz⟩ := no_small_boundary_zero_at_attractor L hU h₀ hx
    have hw : U ∩ ((↑(s.erase x) : Set Vec)ᶜ) ∈ 𝓝 (x : Vec) :=
      (hU.inter (s.erase x).finite_toSet.isClosed.isOpen_compl).mem_nhds
        ⟨hx.1, by simp⟩
    obtain ⟨ρ, hρ, hρU⟩ := Metric.mem_nhds_iff.mp hw
    let r := min (min d e) ρ / 2
    have hmin : 0 < min (min d e) ρ := lt_min (lt_min hd he) hρ
    have hr : 0 < r := half_pos hmin
    have hrlt : r < min (min d e) ρ := half_lt_self hmin
    have hrd : r < d := hrlt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hre : r < e := hrlt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have h2r : 2 * r ≤ ρ := by dsimp [r]; linarith only [min_le_right (min d e) ρ]
    refine ⟨r, hr, ?_, ?_, hdeg r ⟨hr, hrd⟩, hnz r ⟨hr, hre⟩⟩
    · intro y hy
      exact (hρU (ball_subset_ball (hrlt.le.trans (min_le_right _ _)) hy)).1
    · intro y hy
      apply h2r.trans
      by_contra! hdist
      have hyball : (y : Vec) ∈ ball (x : Vec) ρ := hdist
      exact (hρU hyball).2 (Finset.mem_erase.mpr ⟨fun h => hy (Subtype.ext h), y.2⟩)
  choose r hr hVU hsep hdeg hnz using hex
  let V := fun x : s => ball (x : Vec) (r x)
  have hcompact (x : s) : IsCompact (closure (V x)) :=
    (isCompact_closedBall (x : Vec) (r x)).of_isClosed_subset isClosed_closure
      (closure_minimal ball_subset_closedBall isClosed_closedBall)
  have hfront (x : s) : IsCompact (frontier (V x)) :=
    (hcompact x).of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hev : ∀ᶠ q in 𝓝 q₀, ∀ x : s, ∀ y ∈ frontier (V x),
      ‖F (q, y) - F₀ y‖ < ‖F₀ y‖ :=
    eventually_all.mpr fun x => eventually_boundary_close (hfront x) F hF q₀ (hnz x)
  filter_upwards [hev] with q hq hdiff hreg hfinite
  have hroot (x : s) : ∃ y ∈ V x, F (q, y) = 0 ∧ detAt (fun u => F (q, u)) y < 0 := by
    have hf : {y | y ∈ V x ∧ F (q, y) = 0}.Finite :=
      hfinite.subset fun y hy => ⟨hVU x hy.1, hy.2⟩
    have hdeq := degree_eq_of_boundary_perturbation D isOpen_ball (hcompact x)
      h₀.continuous hdiff.continuous (hq x)
    apply exists_negative_det_of_degree_neg_one D hf.toFinset isOpen_ball (hcompact x) hdiff
    · intro y hy hzy
      have hclose := hq x y hy
      rw [hzy, zero_sub, norm_neg] at hclose
      exact (lt_irrefl _ hclose)
    · exact fun _ => hf.mem_toFinset
    · intro y hy
      have hy' := hf.mem_toFinset.mp hy
      exact hreg y (hVU x hy'.1) hy'.2
    · exact hdeq.symm.trans (hdeg x)
  choose ψ hψ hzero hsign using hroot
  refine ⟨ψ, ?_, fun x => ⟨hVU x (hψ x), hzero x, hsign x⟩⟩
  intro x y heq
  by_contra hne
  have h₁ := hsep x y (Ne.symm hne)
  have h₂ := hsep y x hne
  rw [dist_comm (y : Vec) x] at h₁
  have hdisj : Disjoint (V x) (V y) := ball_disjoint_ball (by linarith only [h₁, h₂])
  exact (Set.disjoint_left.mp hdisj) (hψ x) (heq.symm ▸ hψ y)

end ZeroOneCRNT.StabilityCeilingPersistence
