import OMAStatements.S_mse_1242760
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1242760.main := by
  intro n
  rcases Int.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact ⟨2 * k ^ 2 - 7 * k - 1, by rw [hk]; ring⟩
  · exact ⟨2 * k ^ 2 - 5 * k - 4, by rw [hk]; ring⟩
