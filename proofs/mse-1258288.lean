import OMAStatements.S_mse_1258288
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1258288.main := by
  intro x
  rcases Int.even_or_odd' x with ⟨k, rfl | rfl⟩
  · exact ⟨2 * k ^ 2 + 5 * k - 1, by ring⟩
  · exact ⟨2 * k ^ 2 + 7 * k + 2, by ring⟩
