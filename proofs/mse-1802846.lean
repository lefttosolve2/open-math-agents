import OMAStatements.S_mse_1802846
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1802846.main := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    nlinarith [ih]
