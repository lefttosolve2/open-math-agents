import OMAStatements.S_mse_299174
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_299174.main := by
  intro n
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (show 1 ≤ k + 1 + 1 by omega), ih]
    ring
