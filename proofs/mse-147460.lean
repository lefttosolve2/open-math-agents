import OMAStatements.S_mse_147460
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_147460.main := by
  intro n
  induction n with
  | zero => norm_num
  | succ k ih =>
    have e : 2 ^ (3 * (k + 1) + 2) + 5 ^ (k + 1 + 1) = 5 * (2 ^ (3 * k + 2) + 5 ^ (k + 1)) + 3 * 2 ^ (3 * k + 2) := by ring
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_right ih 5) (dvd_mul_right 3 _)
