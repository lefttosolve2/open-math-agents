import OMAStatements.S_mse_422359
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_422359.main := by
  intro n
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring1
