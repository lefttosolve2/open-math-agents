import OMAStatements.S_mse_361912
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_361912.main := by
  intro n r
  exact Nat.choose_le_two_pow n r
