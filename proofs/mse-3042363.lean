import OMAStatements.S_mse_3042363
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3042363.main := by
  intro n
  induction n with
  | zero => norm_num
  | succ k ih =>
    have e : 7 ^ (2 * (k + 1) + 1) + 5 ^ (k + 1 + 3) = 5 * (7 ^ (2 * k + 1) + 5 ^ (k + 3)) + 44 * 7 ^ (2 * k + 1) := by ring
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_right ih 5) (dvd_mul_right 44 _)
