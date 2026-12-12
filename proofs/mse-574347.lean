import OMAStatements.S_mse_574347
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_574347.main := by
  intro n hn
  rcases (show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega) with h | h | h
  · exact ⟨n / 3, 0, by omega⟩
  · exact ⟨(n - 10) / 3, 2, by omega⟩
  · exact ⟨(n - 5) / 3, 1, by omega⟩
