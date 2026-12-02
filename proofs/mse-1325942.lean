import OMAStatements.S_mse_1325942
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1325942.main := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    simp only [one_div, inv_pow, pow_succ]
    first | (field_simp; ring1) | field_simp
