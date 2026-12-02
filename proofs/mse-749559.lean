import OMAStatements.S_mse_749559
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_749559.main := by
  rintro a ⟨k, rfl⟩
  exact ⟨4 * k ^ 2, by ring⟩
