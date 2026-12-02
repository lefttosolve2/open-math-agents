import OMAStatements.S_mse_2035806
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2035806.main := by
  intro x
  have h : 0 ≤ (x ^ 2 - 1) ^ 2 * (x ^ 4 + 3 * x ^ 2 + 1) := by positivity
  nlinarith [h]
