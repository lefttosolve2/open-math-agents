import OMAStatements.S_mse_1440563
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1440563.main := by
  intro a ha M
  exact pow_unbounded_of_one_lt M ha
