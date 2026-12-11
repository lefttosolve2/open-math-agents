import OMAStatements.S_mse_1653844
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1653844.main := by
  intro a b _ _
  have e : (a + b) ^ 4 - 8 * a * b * (a ^ 2 + b ^ 2) = (a - b) ^ 4 := by ring
  have h4 : 0 ≤ (a - b) ^ 4 := by positivity
  linarith
