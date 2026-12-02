import OMAStatements.S_mse_1466848
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1466848.main := by
  intro n m h
  rcases h with ⟨k, rfl⟩
  exact ⟨n * k ^ 2, by ring⟩
