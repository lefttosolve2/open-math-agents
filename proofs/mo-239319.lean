import OMAStatements.S_mo_239319
import Mathlib

/-!
# Three-Dimensional Gaussian Eigenfunction of `Δ - |x|^2`

For `g(x) = exp(-x^2 / 2)` and `F(x, y, z) = g(x) * g(y) * g(z)`, we have
`g''(t) = (t^2 - 1) * g(t)`, so `(Δ - (x^2 + y^2 + z^2)) F(x, y, z) = -3 * F(x, y, z)`.
-/

open OMA.S_mo_239319

private lemma hasDerivAt_g (t : ℝ) : HasDerivAt g (-t * g t) t := by
  have h1 : HasDerivAt (fun s : ℝ => -(s ^ 2 / 2)) (-t) t := by
    exact (((hasDerivAt_pow 2 t).div_const 2).neg).congr_deriv (by ring)
  exact (h1.exp).congr_deriv (by dsimp [g]; ring)

private lemma deriv_g_eq : deriv g = fun t : ℝ => -t * g t := by
  ext t
  exact (hasDerivAt_g t).deriv

private lemma hasDerivAt_deriv_g (t : ℝ) :
    HasDerivAt (deriv g) ((t ^ 2 - 1) * g t) t := by
  rw [deriv_g_eq]
  have hneg : HasDerivAt (fun s : ℝ => -s) (-1 : ℝ) t := (hasDerivAt_id' t).neg
  exact (hneg.mul (hasDerivAt_g t)).congr_deriv (by ring)

private lemma deriv2_g (t : ℝ) : deriv (deriv g) t = (t ^ 2 - 1) * g t :=
  (hasDerivAt_deriv_g t).deriv

/-- The 3D Gaussian `F x y z = exp(-(x^2 + y^2 + z^2) / 2)` satisfies
`ΔF - (x^2 + y^2 + z^2) * F = -3 * F`. -/
theorem OMA.solution : type_of% @OMA.S_mo_239319.main := by
  intro x y z
  have hx : deriv (deriv (fun t : ℝ => F t y z)) x = (x ^ 2 - 1) * F x y z := by
    have hfun : (fun t : ℝ => F t y z) = fun t : ℝ => g t * (g y * g z) := by
      ext t
      simp [F, mul_assoc]
    have h1 : deriv (fun t : ℝ => F t y z) = fun t : ℝ => deriv g t * (g y * g z) := by
      ext t
      rw [hfun]
      exact ((hasDerivAt_g t).mul_const (g y * g z)).deriv.trans (by rw [(hasDerivAt_g t).deriv])
    rw [h1]
    have hd : HasDerivAt (fun t : ℝ => deriv g t * (g y * g z))
        ((x ^ 2 - 1) * g x * (g y * g z)) x :=
      (hasDerivAt_deriv_g x).mul_const (g y * g z)
    rw [hd.deriv]
    dsimp [F]
    ring
  have hy : deriv (deriv (fun t : ℝ => F x t z)) y = (y ^ 2 - 1) * F x y z := by
    have hfun : (fun t : ℝ => F x t z) = fun t : ℝ => g t * (g x * g z) := by
      ext t
      simp [F]
      ring
    have h1 : deriv (fun t : ℝ => F x t z) = fun t : ℝ => deriv g t * (g x * g z) := by
      ext t
      rw [hfun]
      exact ((hasDerivAt_g t).mul_const (g x * g z)).deriv.trans (by rw [(hasDerivAt_g t).deriv])
    rw [h1]
    have hd : HasDerivAt (fun t : ℝ => deriv g t * (g x * g z))
        ((y ^ 2 - 1) * g y * (g x * g z)) y :=
      (hasDerivAt_deriv_g y).mul_const (g x * g z)
    rw [hd.deriv]
    dsimp [F]
    ring
  have hz : deriv (deriv (fun t : ℝ => F x y t)) z = (z ^ 2 - 1) * F x y z := by
    have hfun : (fun t : ℝ => F x y t) = fun t : ℝ => (g x * g y) * g t := by
      ext t
      simp [F]
    have h1 : deriv (fun t : ℝ => F x y t) = fun t : ℝ => (g x * g y) * deriv g t := by
      ext t
      rw [hfun]
      exact ((hasDerivAt_g t).const_mul (g x * g y)).deriv.trans
        (by rw [(hasDerivAt_g t).deriv])
    rw [h1]
    have hd : HasDerivAt (fun t : ℝ => (g x * g y) * deriv g t)
        ((g x * g y) * ((z ^ 2 - 1) * g z)) z :=
      (hasDerivAt_deriv_g z).const_mul (g x * g y)
    rw [hd.deriv]
    dsimp [F]
    ring
  rw [hx, hy, hz]
  ring
