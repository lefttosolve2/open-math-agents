import OMAStatements.S_mse_3023810
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3023810.main := by
  intro n a
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (show 1 ≤ m + 1 by omega), Finset.sum_Icc_succ_top (show 2 ≤ m + 1 + 1 by omega), ih]
    simp
