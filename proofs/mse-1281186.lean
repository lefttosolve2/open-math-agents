import OMAStatements.S_mse_1281186
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1281186.main := by
  intro x hc hs
  have h1 : 1 - Real.sin x ≠ 0 := sub_ne_zero.mpr (Ne.symm hs)
  rw [Real.tan_eq_sin_div_cos, div_sub_div _ _ h1 hc, div_eq_div_iff (mul_ne_zero h1 hc) hc]
  linear_combination Real.cos x * Real.sin_sq_add_cos_sq x
