import OMAStatements.S_mse_98039
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_98039.main := by
  intro n
  induction n with
  | zero => norm_num
  | succ k ih =>
    have e : (k + 1) ^ 3 + (k + 1 + 1) ^ 3 + (k + 1 + 2) ^ 3 = (k ^ 3 + (k + 1) ^ 3 + (k + 2) ^ 3) + 9 * (k ^ 2 + 3 * k + 3) := by ring
    rw [e]
    exact dvd_add ih (dvd_mul_right 9 _)
