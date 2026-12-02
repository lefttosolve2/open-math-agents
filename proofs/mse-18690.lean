import OMAStatements.S_mse_18690
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_18690.main := by
  intro n
  exact Nat.sum_range_choose n
