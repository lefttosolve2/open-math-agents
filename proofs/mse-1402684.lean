import OMAStatements.S_mse_1402684
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1402684.main := by
  intro A h1 h2
  have key : Real.cos (2 * A) * Real.cos A + Real.sin A * Real.sin (2 * A) = Real.cos A := by
    rw [Real.cos_two_mul, Real.sin_two_mul]
    linear_combination (2 * Real.cos A) * Real.sin_sq_add_cos_sq A
  rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, div_mul_div_comm, one_add_div (mul_ne_zero h1 h2),
    show Real.cos A * Real.cos (2 * A) + Real.sin A * Real.sin (2 * A) = Real.cos A by linear_combination key,
    div_mul_cancel_left₀ h1, inv_mul_eq_div]
