import OMAStatements.S_mo_239319
import Mathlib

open OMA.S_mo_239319

/-!
With g(t) = exp(-t^2/2) we have g' = -t g and g'' = (t^2 - 1) g. Each second partial derivative of
F = g(x) g(y) g(z) is (coordinate^2 - 1) F, so the Laplacian is (x^2 + y^2 + z^2 - 3) F.
-/

theorem OMA.solution : type_of% @OMA.S_mo_239319.main := by
  intro x y z
  have hg1 : ∀ t, HasDerivAt g (-t * g t) t := by
    intro t
    have h := ((hasDerivAt_pow 2 t).div_const 2).neg.exp
    refine h.congr_deriv ?_
    have h2 : -((2 : ℕ) * t ^ (2 - 1) / 2 : ℝ) = -t := by norm_num
    rw [h2, mul_comm]
    rfl
  have hg2 : ∀ t, HasDerivAt (fun s => -s * g s)
      ((t ^ 2 - 1) * g t) t := by
    intro t
    refine ((hasDerivAt_id' t).neg.mul (hg1 t)).congr_deriv ?_
    simp only [Pi.neg_apply]
    ring
  have d1 : deriv (fun t => F t y z) = fun t =>
      -t * g t * g y * g z := by
    funext t
    exact (((hg1 t).mul_const _).mul_const _).deriv
  have e1 : deriv (fun t =>
      -t * g t * g y * g z) x =
      (x ^ 2 - 1) * g x * g y * g z :=
    (((hg2 x).mul_const _).mul_const _).deriv
  have d2 : deriv (fun t => F x t z) = fun t =>
      g x * (-t * g t) * g z := by
    funext t
    exact (((hg1 t).const_mul _).mul_const _).deriv
  have e2 : deriv (fun t =>
      g x * (-t * g t) * g z) y =
      g x * ((y ^ 2 - 1) * g y) * g z :=
    (((hg2 y).const_mul _).mul_const _).deriv
  have d3 : deriv (fun t => F x y t) = fun t =>
      g x * g y * (-t * g t) := by
    funext t
    exact ((hg1 t).const_mul _).deriv
  have e3 : deriv (fun t =>
      g x * g y * (-t * g t)) z =
      g x * g y * ((z ^ 2 - 1) * g z) :=
    ((hg2 z).const_mul _).deriv
  rw [d1, d2, d3, e1, e2, e3]
  unfold F
  ring
