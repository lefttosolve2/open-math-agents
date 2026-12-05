import OMAStatements.S_mse_3093232
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3093232.main := by
  intro x y
  have h := abs_sub_abs_le_abs_sub x y
  nlinarith [abs_nonneg y, abs_nonneg (x - y), mul_nonneg (abs_nonneg y) (abs_nonneg (x - y))]
