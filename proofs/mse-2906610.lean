import OMAStatements.S_mse_2906610
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2906610.main := by
  intro n
  induction n with
  | zero => norm_num
  | succ k ih =>
    have e : 11 ^ (k + 1 + 2) + 12 ^ (2 * (k + 1) + 1) = 11 * (11 ^ (k + 2) + 12 ^ (2 * k + 1)) + 133 * 12 ^ (2 * k + 1) := by ring
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_right ih 11) (dvd_mul_right 133 _)
