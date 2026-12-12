import OMAStatements.S_mse_940990
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_940990.main := by
  intro n
  exact Nat.sum_range_choose n
