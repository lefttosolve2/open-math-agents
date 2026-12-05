import OMAStatements.S_mse_1058655
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1058655.main := by
  intro n
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    ring
