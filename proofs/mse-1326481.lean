import OMAStatements.S_mse_1326481
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1326481.main := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    have e : (k + 1) ^ 2 + (k + 1) = (k ^ 2 + k) + 2 * (k + 1) := by ring
    rw [e]
    exact dvd_add ih (dvd_mul_right 2 _)
