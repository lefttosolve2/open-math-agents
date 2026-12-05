import OMAStatements.S_mse_2108596
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2108596.main := by
  intro n
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    first | (field_simp; ring) | field_simp
