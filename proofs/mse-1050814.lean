import OMAStatements.S_mse_1050814
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1050814.main := by
  intro n hn
  clear hn
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    ring
