import OMAStatements.S_mse_2161780
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2161780.main := by
  intro n
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    rw [div_add_div _ _ (by positivity) (by positivity), div_eq_div_iff (by positivity) (by positivity)]
    ring
