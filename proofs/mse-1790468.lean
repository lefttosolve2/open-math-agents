import OMAStatements.S_mse_1790468
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1790468.main := by
  intro n
  exact ⟨2 * n, -3 * n, by ring⟩
