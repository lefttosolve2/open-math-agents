import OMAStatements.S_mse_509266
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_509266.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := Nat.fib_two_mul (m + 1)
  have h2 : Nat.fib (m + 1 + 1) = Nat.fib m + Nat.fib (m + 1) := Nat.fib_add_two
  have h3 : 2 * Nat.fib (m + 1 + 1) - Nat.fib (m + 1) = 2 * Nat.fib m + Nat.fib (m + 1) := by omega
  rw [h3] at h
  have hz : (Nat.fib (2 * (m + 1)) : ℤ) = (Nat.fib (m + 1) : ℤ) * (2 * (Nat.fib m : ℤ) + (Nat.fib (m + 1) : ℤ)) := by exact_mod_cast h
  have h2z : (Nat.fib (m + 1 + 1) : ℤ) = (Nat.fib m : ℤ) + (Nat.fib (m + 1) : ℤ) := by exact_mod_cast h2
  rw [Nat.add_sub_cancel]
  linear_combination hz - ((Nat.fib (m + 1 + 1) : ℤ) + (Nat.fib m : ℤ) + (Nat.fib (m + 1) : ℤ)) * h2z
