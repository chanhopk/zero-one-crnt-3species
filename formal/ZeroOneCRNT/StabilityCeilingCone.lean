module

public import ZeroOneCRNT.Cone42

set_option linter.style.header false

/-! The coefficient determinant obstruction on the restricted product cone. -/

@[expose] public section

namespace ZeroOneCRNT.StabilityCeilingCone

/-- The quadratic-coefficient matrix with columns `yz`, `xz`, and `xy`. -/
def quadraticMatrix (p : Coeff21) : Matrix Species Species ℝ :=
  !![row p 0 3, -row p 0 6, -row p 0 5;
    -row p 1 6, row p 1 3, -row p 1 5;
    -row p 2 6, -row p 2 5, row p 2 3]

/-- A positive coefficient determinant supplies a nonnegative vector whose
image has positive entry sum, contrary to the restricted cone's column sums. -/
theorem quadraticMatrix_det_nonpos (p : Coeff21) (hp : InCone42 p) :
    (quadraticMatrix p).det ≤ 0 := by
  let a := row p 0 3
  let b := row p 1 3
  let c := row p 2 3
  let u := row p 0 6
  let v := row p 0 5
  let w := row p 1 6
  let s := row p 1 5
  let t := row p 2 6
  let q := row p 2 5
  let m := a * b - u * w
  have hn (i : Species) (k : Fin 7) : 0 ≤ row p i k := p.nonneg _ _
  have hdet : (quadraticMatrix p).det =
      c * m - (a * s * q + v * b * t + v * w * q + u * s * t) := by
    rw [quadraticMatrix, Matrix.det_fin_three]
    simp [m, a, b, c, u, v, w, s, t, q]
    ring
  by_contra! hpos
  have hm : 0 < m := by
    by_contra! hnonpos
    have hcm := mul_nonpos_of_nonneg_of_nonpos (hn 2 3) hnonpos
    have h₁ := mul_nonneg (mul_nonneg (hn 0 3) (hn 1 5)) (hn 2 5)
    have h₂ := mul_nonneg (mul_nonneg (hn 0 5) (hn 1 3)) (hn 2 6)
    have h₃ := mul_nonneg (mul_nonneg (hn 0 5) (hn 1 6)) (hn 2 5)
    have h₄ := mul_nonneg (mul_nonneg (hn 0 6) (hn 1 5)) (hn 2 6)
    change c * m ≤ 0 at hcm
    change 0 ≤ a * s * q at h₁
    change 0 ≤ v * b * t at h₂
    change 0 ≤ v * w * q at h₃
    change 0 ≤ u * s * t at h₄
    linarith only [hdet, hpos, hcm, h₁, h₂, h₃, h₄]
  let x := b * v + u * s
  let y := w * v + a * s
  have hx : 0 ≤ x := add_nonneg (mul_nonneg (hn 1 3) (hn 0 5)) (mul_nonneg (hn 0 6) (hn 1 5))
  have hy : 0 ≤ y := add_nonneg (mul_nonneg (hn 1 6) (hn 0 5)) (mul_nonneg (hn 0 3) (hn 1 5))
  have ha : a - w - t ≤ 0 := by have h := hp.1; change a ≤ w + t at h; linarith only [h]
  have hb : b - u - q ≤ 0 := by have h := hp.2.1; change b ≤ u + q at h; linarith only [h]
  have hc : c - v - s ≤ 0 := by have h := hp.2.2; change c ≤ v + s at h; linarith only [h]
  have hsum : (quadraticMatrix p).det = (a - w - t) * x + (b - u - q) * y + (c - v - s) * m := by
    rw [hdet]
    dsimp [x, y, m]
    ring
  rw [hsum] at hpos
  exact (not_lt_of_ge (add_nonpos (add_nonpos (mul_nonpos_of_nonpos_of_nonneg ha hx)
    (mul_nonpos_of_nonpos_of_nonneg hb hy)) (mul_nonpos_of_nonpos_of_nonneg hc hm.le))) hpos

end ZeroOneCRNT.StabilityCeilingCone
