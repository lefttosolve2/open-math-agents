import OMAStatements.S_mse_1112926
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1112926.main := by
  intro r h n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have e1 : m + 2 - 1 = m + 1 := by omega
  have e2 : m + 2 - 2 = m := by omega
  rw [e1, e2, h, h, h]
  ring1
