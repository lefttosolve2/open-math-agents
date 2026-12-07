import OMAStatements.S_mo_413403
import Mathlib

/-!
# Exponential kernel convolution uniqueness (MathOverflow 413403)

Factors `exp (a * (t - z)) = exp (a * (z₀ - z)) * exp (a * (t - z₀))` using `Complex.exp_add`
and pulls the constant factor out of the interval integral via `intervalIntegral.integral_const_mul`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_413403.main := by
  intro a z₀ lo hi f hz z
  have hfac : ∀ t : ℝ, Complex.exp (a * ((t : ℂ) - z)) * f t =
      Complex.exp (a * (z₀ - z)) * (Complex.exp (a * ((t : ℂ) - z₀)) * f t) := by
    intro t
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  simp_rw [hfac]
  rw [intervalIntegral.integral_const_mul, hz, mul_zero]
