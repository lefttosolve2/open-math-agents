import OMAStatements.S_mse_3943400
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3943400.main := by
  intro n
  induction n with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    ring
