import OMAStatements.S_mse_2104682
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2104682.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h : (m + 2) ^ 5 + (m + 2) ^ 4 + 1 = ((m + 2) ^ 2 + (m + 2) + 1) * (m ^ 3 + 6 * m ^ 2 + 11 * m + 7) := by ring
  rw [h]
  first
    | exact Nat.not_prime_mul (by intro h; nlinarith) (by intro h; nlinarith)
    | exact Nat.not_prime_mul (by nlinarith) (by nlinarith)
