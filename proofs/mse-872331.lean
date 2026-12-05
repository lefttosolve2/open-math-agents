import OMAStatements.S_mse_872331
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_872331.main := by
  intro a b
  exact ⟨b ^ 2 - 4 * a * b - 3 * a ^ 2, by ring⟩
