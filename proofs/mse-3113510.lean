import OMAStatements.S_mse_3113510
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3113510.main := by
  intro n hn
  rcases (show n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 by omega) with h | h | h | h
  · exact ⟨n / 4, 0, by omega⟩
  · exact ⟨(n - 5) / 4, 1, by omega⟩
  · exact ⟨(n - 10) / 4, 2, by omega⟩
  · exact ⟨(n - 15) / 4, 3, by omega⟩
