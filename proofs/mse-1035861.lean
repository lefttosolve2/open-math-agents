import OMAStatements.S_mse_1035861
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1035861.main := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, show 2 * (n + 1) = 2 * n + 2 by ring, Nat.fib_add_two]
