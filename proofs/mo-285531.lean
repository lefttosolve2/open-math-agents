import OMAStatements.S_mo_285531
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_285531.main := by
  intro u
  have h1 : ∀ s : ℝ, deriv (u s) = fun x => 2 * s * x := by
    intro s
    funext x
    have h := ((hasDerivAt_pow 2 x).const_mul s).deriv
    simp only [u]
    rw [h]
    norm_num
    ring
  have h2 : ∀ s : ℝ, deriv (deriv (u s)) 0 = 2 * s := by
    intro s
    rw [h1 s]
    have h := ((hasDerivAt_id' (0:ℝ)).const_mul (2 * s)).deriv
    rw [h]
    ring
  simp only [h2]
  rw [intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const]
  norm_num
