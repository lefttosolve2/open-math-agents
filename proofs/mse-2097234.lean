import OMAStatements.S_mse_2097234
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2097234.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have e : (k + 1) ^ 2 - (k + 1) + 1 = (k + 1) * k + 1 := by
    have : (k + 1) ^ 2 = (k + 1) * k + (k + 1) := by ring
    omega
  rw [e]
  exact Nat.isCoprime_iff_coprime.mp ⟨-(k : ℤ), 1, by push_cast; ring⟩
