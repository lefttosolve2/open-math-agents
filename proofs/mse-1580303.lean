import OMAStatements.S_mse_1580303
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1580303.main := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    first | (field_simp; ring1) | field_simp
