import OMAStatements.S_mse_1565738
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1565738.main := by
  intro a d n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring
