import OMAStatements.S_mse_674131
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_674131.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [show m + 1 - 1 = m by omega]
  exact ⟨3 ^ m, by ring⟩
