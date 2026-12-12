import OMAStatements.S_mse_94514
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_94514.main := by
  intro n hn
  exact Int.alternating_sum_range_choose_of_ne hn
