import OMAStatements.S_mse_1745647
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1745647.main := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_right_comm, ih, Nat.factorial_succ (n + 1)]
    ring
