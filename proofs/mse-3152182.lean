import OMAStatements.S_mse_3152182
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3152182.main := by
  intro n
  induction n with
  | zero => simp [Finset.sum_range_succ, Nat.fib_two]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have e1 : Nat.fib (2 * k + 2 + 1) = Nat.fib (2 * k + 1) + Nat.fib (2 * k + 2) := Nat.fib_add_two
    have e2 : Nat.fib (2 * k + 2 + 2) = Nat.fib (2 * k + 2) + Nat.fib (2 * k + 2 + 1) := Nat.fib_add_two
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, e2, e1]
    push_cast
    ring
