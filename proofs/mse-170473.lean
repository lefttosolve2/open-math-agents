import OMAStatements.S_mse_170473
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_170473.main := by
  intro A hc hs hsc
  have hcs : Real.cos A + Real.sin A ≠ 0 := by rwa [add_comm]
  rw [Real.tan_eq_sin_div_cos]
  rw [div_sub_div _ _ hc hs, div_add_div _ _ hc hs, div_div_div_cancel_right₀ (mul_ne_zero hc hs)]
  rw [div_sub_one hc, div_add_one hc, div_div_div_cancel_right₀ hc]
  ring
