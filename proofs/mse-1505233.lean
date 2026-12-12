import OMAStatements.S_mse_1505233
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1505233.main := by
  intro n
  cases n with
  | zero => simp
  | succ m =>
    rw [Nat.fib_two_mul]
    have h1 : Nat.fib (m + 1 + 1) = Nat.fib m + Nat.fib (m + 1) := Nat.fib_add_two
    simp only [Nat.add_sub_cancel]
    rw [h1]
    congr 1
    omega
