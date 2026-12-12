import OMAStatements.S_mse_632615
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_632615.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have e : (m + 2) ^ 4 + 4 = (m ^ 2 + 6 * m + 10) * (m ^ 2 + 2 * m + 2) := by ring
  rw [e]
  exact Nat.not_prime_mul (by omega) (by omega)
