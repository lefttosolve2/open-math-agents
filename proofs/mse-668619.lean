import OMAStatements.S_mse_668619
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_668619.main := by
  intro A B hA hB
  rw [Real.sin_add, Real.sin_sub, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
  rw [div_add_div _ _ hA hB, div_sub_div _ _ hA hB, div_div_div_cancel_right₀ (mul_ne_zero hA hB)]
