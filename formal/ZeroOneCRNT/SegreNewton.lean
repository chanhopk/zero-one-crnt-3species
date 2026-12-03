module

public import ZeroOneCRNT.SegreProjection
public import ZeroOneCRNT.QuinticNewton

set_option linter.style.header false

/-! Newton inequalities for the monic oriented coefficients of projected quintics. -/

@[expose] public section

namespace ZeroOneCRNT

open Polynomial

/-- The sign-corrected coefficient of the monic quintic in degree `j`. -/
noncomputable def quinticOrientedCoefficient (E : ℝ[X]) (j : ℕ) : ℝ :=
    (-1 : ℝ) ^ (5 - j) * (E.coeff j / E.leadingCoeff)

/-- The scaled Newton expression using the archive's polynomial degree index. -/
noncomputable def quinticNewtonDifference (E : ℝ[X]) (j : ℕ) : ℝ :=
  let c := quinticOrientedCoefficient E
  (Nat.choose 5 (j - 1) : ℝ) * (Nat.choose 5 (j + 1) : ℝ) * c j ^ 2 -
    (Nat.choose 5 j : ℝ) ^ 2 * c (j - 1) * c (j + 1)

theorem quinticNewtonDifference_nonneg_of_real_roots (E : ℝ[X]) (hE : E ≠ 0)
    (hdegree : E.natDegree = 5) (hroots : E.roots.card = 5)
    {j : ℕ} (hj : 0 < j) (hj5 : j < 5) : 0 ≤ quinticNewtonDifference E j := by
  have hcard := hroots.trans hdegree.symm
  have hcoef (k : ℕ) (hk : k ≤ 5) :
      quinticOrientedCoefficient E k = E.roots.esymm (5 - k) :=
    monicQuinticAlternatingCoefficient_eq_esymm E hE hdegree hcard k hk
  unfold quinticNewtonDifference
  dsimp only
  rw [hcoef j (by omega), hcoef (j - 1) (by omega), hcoef (j + 1) (by omega)]
  have h := QuinticNewton.multiset_scaledNewton_nonneg hroots (k := 5 - j) (by omega) (by omega)
  interval_cases j <;> norm_num [QuinticNewton.scaledNewton, Nat.choose] at h ⊢ <;>
    nlinarith only [h]

/-- Five nondegenerate physical equilibria force all four weak Newton tests
for each nonzero specialized projection. -/
theorem physical_projectedEliminant_newton_of_five (κ : StdReaction → ℝ)
    (hκ : ∀ e, 0 ≤ κ e) (axis : Species)
    (hE : projectedEliminant (coeffOfRates κ hκ) axis ≠ 0)
    (s : Fin 5 → State) (hinj : Function.Injective s) (hs : ∀ i, IsNondegeneratePosSS κ (s i))
    {j : ℕ} (hj : 0 < j) (hj5 : j < 5) :
    0 ≤ quinticNewtonDifference (projectedEliminant (coeffOfRates κ hκ) axis) j := by
  let p := coeffOfRates κ hκ
  have hss (i : Fin 5) : f21 p (s i) = (0, 0, 0) ∧ detJ21 p (s i) ≠ 0 := by
    obtain ⟨_, hf, hd⟩ := hs i
    refine ⟨?_, ?_⟩
    · rwa [(coeffOfRates_agrees κ hκ).1]
    · change (J21 p (s i)).det ≠ 0
      rwa [(coeffOfRates_agrees κ hκ).2]
  obtain ⟨hdegree, hroots⟩ := projectedEliminant_roots_eq_of_five p axis hE s hinj hss
  apply quinticNewtonDifference_nonneg_of_real_roots _ hE hdegree _ hj hj5
  rw [hroots]
  simp

end ZeroOneCRNT
