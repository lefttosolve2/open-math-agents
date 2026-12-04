import OMAStatements.S_mse_500440
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_500440.main := by
  intro n
  induction n with
  | zero => norm_num
  | succ k ih =>
    have e : 2 ^ (k + 1 + 1) + 3 ^ (3 * (k + 1) + 1) = 2 * (2 ^ (k + 1) + 3 ^ (3 * k + 1)) + 5 * (5 * 3 ^ (3 * k + 1)) := by ring
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_right ih 2) (dvd_mul_right 5 _)
