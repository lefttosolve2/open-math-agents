import OMAStatements.S_mse_2920688
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2920688.main := by
  intro n A B
  exact Matrix.transpose_mul A B
