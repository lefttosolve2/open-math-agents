import OMAStatements.S_mse_541653
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_541653.main := by
  intro n
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    ring
