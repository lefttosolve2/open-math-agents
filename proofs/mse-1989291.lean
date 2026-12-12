import OMAStatements.S_mse_1989291
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1989291.main := by
  intro n
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    ring
