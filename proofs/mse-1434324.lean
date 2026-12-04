import OMAStatements.S_mse_1434324
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1434324.main := by
  have aux : ∀ m : ℕ, (Nat.fib (m + 1) : ℤ) * Nat.fib (m + 2) - Nat.fib m * Nat.fib (m + 3) = (-1) ^ m := by
    intro m
    induction m with
    | zero => simp [Nat.fib_add_two]
    | succ m ih =>
      have h2 : (Nat.fib (m + 2) : ℤ) = Nat.fib (m + 1) + Nat.fib m := by
        rw [Nat.fib_add_two]
        push_cast
        ring
      have h4 : (Nat.fib (m + 4) : ℤ) = Nat.fib (m + 3) + Nat.fib (m + 2) := by
        rw [show m + 4 = (m + 2) + 2 by ring, Nat.fib_add_two]
        push_cast
        ring
      show (Nat.fib (m + 2) : ℤ) * Nat.fib (m + 3) - Nat.fib (m + 1) * Nat.fib (m + 4) = (-1) ^ (m + 1)
      rw [pow_succ]
      linear_combination (-1 : ℤ) * ih + (Nat.fib (m + 3) : ℤ) * h2 - (Nat.fib (m + 1) : ℤ) * h4
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [show m + 1 - 1 = m by omega, show m + 1 + 1 = m + 2 by ring, show m + 1 + 2 = m + 3 by ring, aux m]
  ring
