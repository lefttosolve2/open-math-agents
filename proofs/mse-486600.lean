import OMAStatements.S_mse_486600
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_486600.main := by
  intro a b x
  have e : x ^ 3 - b * x ^ 2 + a ^ 2 * x - a ^ 2 * b
      = (x - b) * ((x - a * Complex.I) * (x + a * Complex.I)) := by
    linear_combination ((x - (b : ℂ)) * (a : ℂ) ^ 2) * Complex.I_sq
  rw [e, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
