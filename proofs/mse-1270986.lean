import OMAStatements.S_mse_1270986
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1270986.main := by
  intro n h
  linear_combination (n - 5) * h
