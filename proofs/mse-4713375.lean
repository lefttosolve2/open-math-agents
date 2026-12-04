import OMAStatements.S_mse_4713375
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4713375.main := by
  intro n
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, pow_succ]
    ring
