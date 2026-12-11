import OMAStatements.S_mse_2773939
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2773939.main := by
  intro n hn
  obtain h | h | h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  · exact ⟨n / 3, 0, by omega⟩
  · exact ⟨n / 3 - 1, 1, by omega⟩
  · exact ⟨n / 3 - 2, 2, by omega⟩
