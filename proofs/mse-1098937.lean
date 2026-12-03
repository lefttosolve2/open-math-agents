import OMAStatements.S_mse_1098937
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1098937.main := by
  intro a
  rcases Int.even_or_odd' a with ⟨k, rfl | rfl⟩
  · exact ⟨2 * k ^ 2 - 5 * k + 3, by ring⟩
  · exact ⟨2 * k ^ 2 - 3 * k + 1, by ring⟩
