import OMAStatements.S_mse_120704
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_120704.main := by
  intro A h
  rw [Real.tan_eq_sin_div_cos, Real.sin_two_mul, Real.cos_two_mul]
  have h2 : 1 + (2 * Real.cos A ^ 2 - 1) = 2 * Real.cos A ^ 2 := by ring
  rw [h2]
  have h3 : 2 * Real.cos A ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 h)
  rw [div_eq_div_iff h h3]
  ring
