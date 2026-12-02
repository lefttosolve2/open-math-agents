import OMAStatements.S_mse_2200363
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2200363.main := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring
