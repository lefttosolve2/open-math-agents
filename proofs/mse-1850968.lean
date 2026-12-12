import OMAStatements.S_mse_1850968
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1850968.main := by
  intro n
  induction n with
  | zero => norm_num
  | succ k ih =>
    have e : (3 : ℤ) ^ (2 * (k + 1) + 3) + 40 * ((k + 1 : ℕ) : ℤ) - 27
        = 9 * (3 ^ (2 * k + 3) + 40 * (k : ℤ) - 27) + 64 * (4 - 5 * (k : ℤ)) := by
      push_cast
      ring
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_right ih 9) (dvd_mul_right 64 _)
