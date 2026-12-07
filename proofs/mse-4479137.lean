import OMAStatements.S_mse_4479137
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4479137.main := by
  intro x y a
  have h := abs_add_le x y
  have hx := abs_nonneg x
  have hy := abs_nonneg y
  have hxy := abs_nonneg (x + y)
  split_ifs <;> linarith
