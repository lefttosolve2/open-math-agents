import OMAStatements.S_mse_4699311
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4699311.main := by
  intro n
  induction n with
  | zero => norm_num
  | succ k ih =>
    have e : 4 ^ (2 * (k + 1) + 1) + 5 ^ (2 * (k + 1) + 1) + 6 ^ (2 * (k + 1) + 1) =
        16 * (4 ^ (2 * k + 1) + 5 ^ (2 * k + 1) + 6 ^ (2 * k + 1)) + 15 * (3 * 5 ^ (2 * k) + 8 * 6 ^ (2 * k)) := by
      ring
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_right ih 16) (dvd_mul_right 15 _)
