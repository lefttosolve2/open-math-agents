import OMAStatements.S_mse_3635950
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3635950.main := by
  intro a b c
  have e : ((a + b) * (a - c)) ^ 2 - 4 * (a ^ 2 - b * c) * (a * (b - c)) = ((a - b) * (a + c)) ^ 2 := by ring
  rw [e]
  positivity
