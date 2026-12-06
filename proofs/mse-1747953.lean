import OMAStatements.S_mse_1747953
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1747953.main := by
  intro x
  induction x with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    ring
