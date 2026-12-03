import OMAStatements.S_mse_671733
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_671733.main := by
  intro a ha
  obtain ⟨k, rfl⟩ := ha
  exact ⟨k ^ 2 + 3 * k + 3, by ring⟩
