import OMAStatements.S_mse_1439002
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1439002.main := by
  intro n _
  have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h with h | h | h
  · obtain ⟨q, rfl⟩ : ∃ q, n = 3 * q := ⟨n / 3, by omega⟩
    exact ⟨9 * q ^ 3 - 4 * q, by ring⟩
  · obtain ⟨q, rfl⟩ : ∃ q, n = 3 * q + 1 := ⟨n / 3, by omega⟩
    exact ⟨9 * q ^ 3 + 9 * q ^ 2 - q - 1, by ring⟩
  · obtain ⟨q, rfl⟩ : ∃ q, n = 3 * q + 2 := ⟨n / 3, by omega⟩
    exact ⟨9 * q ^ 3 + 18 * q ^ 2 + 8 * q, by ring⟩
