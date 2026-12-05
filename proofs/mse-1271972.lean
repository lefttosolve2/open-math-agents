import OMAStatements.S_mse_1271972
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1271972.main := by
  intro a b ⟨k, hk⟩
  have h4 : 4 * (a ^ 2 - 5 * b ^ 2) = 11 * (k * (2 * a - 3 * b) - b ^ 2) := by linear_combination (2 * a - 3 * b) * hk
  exact ⟨3 * (k * (2 * a - 3 * b) - b ^ 2) - (a ^ 2 - 5 * b ^ 2), by linear_combination 3 * h4⟩
