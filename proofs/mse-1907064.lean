import OMAStatements.S_mse_1907064
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1907064.main := by
  intro x hx
  have h := Real.one_sub_sq_div_two_le_cos (x := x)
  have hx2 : 0 < x ^ 2 := lt_of_le_of_ne (sq_nonneg x) (Ne.symm (pow_ne_zero 2 hx))
  linarith
