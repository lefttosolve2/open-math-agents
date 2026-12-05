import OMAStatements.S_mse_1928184
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1928184.main := by
  intro n hn
  replace hn : 4 ≤ n := hn
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have ih' := ih
    have hmono : Nat.fib (k - 1) ≤ Nat.fib k := Nat.fib_mono (by omega)
    have hrec : Nat.fib (k + 1) = Nat.fib (k - 1) + Nat.fib k := by
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      show Nat.fib (j + 2) = Nat.fib (j + 1 - 1) + Nat.fib (j + 1)
      rw [Nat.fib_add_two, Nat.add_sub_cancel]
    have h2 : Nat.fib (k + 1) ≤ k * Nat.fib k := by nlinarith
    rw [Nat.factorial_succ]
    calc (k + 1) * Nat.fib (k + 1) ≤ (k + 1) * (k * Nat.fib k) := Nat.mul_le_mul_left _ h2
      _ < (k + 1) * Nat.factorial k := by nlinarith
