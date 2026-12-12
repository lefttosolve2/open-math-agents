import OMAStatements.S_mse_533039
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_533039.main := by
  intro x hx n
  have hx1 : x - 1 ≠ 0 := sub_ne_zero.2 hx
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    first | (field_simp; ring) | field_simp
