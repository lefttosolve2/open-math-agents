import OMAStatements.S_mse_1803862
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1803862.main := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    ring
