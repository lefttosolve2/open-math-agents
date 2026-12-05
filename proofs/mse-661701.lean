import OMAStatements.S_mse_661701
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_661701.main := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    field_simp
    ring
