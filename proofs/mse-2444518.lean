import OMAStatements.S_mse_2444518
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2444518.main := by
  intro n
  exact Nat.sum_range_choose_halfway n
