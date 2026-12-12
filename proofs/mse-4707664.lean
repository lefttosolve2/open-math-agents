import OMAStatements.S_mse_4707664
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4707664.main := by
  intro x
  have h := Real.add_one_le_exp (x ^ 2 / 2)
  nlinarith [sq_nonneg (x - 1)]
