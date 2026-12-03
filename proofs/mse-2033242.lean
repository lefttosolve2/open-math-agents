import OMAStatements.S_mse_2033242
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2033242.main := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring
