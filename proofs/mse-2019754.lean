import OMAStatements.S_mse_2019754
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2019754.main := by
  intro n hn
  rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h | h | h
  · exact ⟨0, n / 3, by omega⟩
  · exact ⟨2, (n - 10) / 3, by omega⟩
  · exact ⟨1, (n - 5) / 3, by omega⟩
