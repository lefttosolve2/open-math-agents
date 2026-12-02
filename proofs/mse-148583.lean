import OMAStatements.S_mse_148583
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_148583.main := by
  intro n
  exact Nat.sum_range_choose_sq n
