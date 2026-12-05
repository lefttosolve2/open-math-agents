import OMAStatements.S_mse_72636
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_72636.main := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    ring
