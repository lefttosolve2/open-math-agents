import OMAStatements.S_mse_2690096
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2690096.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 : Nat.fib (2 * (m + 1)) = Nat.fib m * Nat.fib (m + 1) + Nat.fib (m + 1) * Nat.fib (m + 2) := by
    rw [show 2 * (m + 1) = m + (m + 1) + 1 by ring]
    exact Nat.fib_add m (m + 1)
  have h2 : Nat.fib (m + 2) = Nat.fib m + Nat.fib (m + 1) := Nat.fib_add_two
  rw [show m + 1 - 1 = m by omega, show m + 1 + 1 = m + 2 by ring, h1, h2]
  push_cast
  ring
