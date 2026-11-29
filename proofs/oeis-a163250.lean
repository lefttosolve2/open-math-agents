import OMAStatements.S_oeis_a163250
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a163250.main := by
  have h : ∀ k, k ^ 2 + 4 * k + 8 ≤ Nat.fib (k + 6) ∧ k ^ 2 + 6 * k + 13 ≤ Nat.fib (k + 7) := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      have := Nat.fib_add_two (n := k + 6)
      constructor <;> nlinarith
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have := Nat.fib_add_two (n := m + 6)
  simp only [OMA.S_oeis_a163250.a, show m + 2 - 1 = m + 1 by omega, Nat.add_sub_cancel]
  zify [(h m).1, (h (m + 1)).1, (h (m + 2)).1] at *
  linarith
