import OMAStatements.S_mse_2433891
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2433891.main := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : Nat.fib (n + 1 + 2) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two
    rw [Finset.sum_range_succ]
    omega
