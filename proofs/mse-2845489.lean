import OMAStatements.S_mse_2845489
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2845489.main := by
  intro n
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    ring
