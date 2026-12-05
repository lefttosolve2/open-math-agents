import OMAStatements.S_mse_155040
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_155040.main := by
  intro n _
  exact ⟨n ^ 2 + 3 * n + 1, by ring⟩
