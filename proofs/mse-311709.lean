import OMAStatements.S_mse_311709
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_311709.main := by
  intro n
  induction n with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, div_pow]
    first
    | (field_simp; ring)
    | field_simp
    | ring
