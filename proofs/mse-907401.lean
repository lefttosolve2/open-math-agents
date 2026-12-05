import OMAStatements.S_mse_907401
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_907401.main := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.factorial_succ (n + 1)]
    nlinarith [ih, Nat.factorial_pos (n + 1), Nat.zero_le (n * Nat.factorial (n + 1))]
