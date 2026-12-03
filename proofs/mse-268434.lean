import OMAStatements.S_mse_268434
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_268434.main := by
  intro N
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    field_simp
    ring
