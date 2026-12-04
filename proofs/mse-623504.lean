import OMAStatements.S_mse_623504
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_623504.main := by
  intro n
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring
