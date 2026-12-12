import OMAStatements.S_mo_413403
import Mathlib

open OMA.S_mo_413403 in
theorem OMA.solution : type_of% @OMA.S_mo_413403.main := by
  intro a z₀ lo hi f hz
  intro z
  have e : ∀ t : ℝ, Complex.exp (a * ((t : ℂ) - z)) * f t =
      Complex.exp (a * (z₀ - z)) * (Complex.exp (a * ((t : ℂ) - z₀)) * f t) := by
    intro t
    rw [← mul_assoc, ← Complex.exp_add]; congr 2; ring
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul, hz, mul_zero]
