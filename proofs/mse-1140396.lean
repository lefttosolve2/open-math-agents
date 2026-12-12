import OMAStatements.S_mse_1140396
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1140396.main := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [Nat.factorial_succ]
    nlinarith [mul_lt_mul_of_pos_left ih (Nat.succ_pos n)]
