import OMAStatements.S_mse_295788
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_295788.main := by
  intro n
  exact ⟨3 * n, -2 * n, by ring⟩
