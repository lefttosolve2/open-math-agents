import OMAStatements.S_mse_1332354
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1332354.main := by
  intro n hn
  have cas : ∀ m : ℕ, Nat.fib (2 * m + 1) ^ 2 = Nat.fib (2 * m + 1) * Nat.fib (2 * m) + Nat.fib (2 * m) ^ 2 + 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have e1 : Nat.fib (2 * m + 2) = Nat.fib (2 * m) + Nat.fib (2 * m + 1) := Nat.fib_add_two
      have e2 : Nat.fib (2 * m + 3) = Nat.fib (2 * m + 1) + Nat.fib (2 * m + 2) := Nat.fib_add_two
      rw [show 2 * (m + 1) = 2 * m + 2 by ring, show 2 * m + 2 + 1 = 2 * m + 3 by ring, e2, e1]
      nlinarith [ih]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h2 : Nat.fib (2 * m + 2) = Nat.fib (2 * m) + Nat.fib (2 * m + 1) := Nat.fib_add_two
  have h3 : Nat.fib (2 * m + 3) = Nat.fib (2 * m + 1) + Nat.fib (2 * m + 2) := Nat.fib_add_two
  have h4 : Nat.fib (2 * m + 4) = Nat.fib (2 * m + 2) + Nat.fib (2 * m + 3) := Nat.fib_add_two
  rw [show 2 * (m + 1) = 2 * m + 2 by ring, show 2 * m + 2 + 2 = 2 * m + 4 by ring,
    show 2 * m + 2 - 2 = 2 * m by omega, h4, h3, h2]
  nlinarith [cas m]
