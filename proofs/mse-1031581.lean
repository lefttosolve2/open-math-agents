import OMAStatements.S_mse_1031581
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1031581.main := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have e : (6 : ℤ) ^ (k + 1) - 5 * ((k + 1 : ℕ) : ℤ) + 4 = 6 * ((6 : ℤ) ^ k - 5 * (k : ℤ) + 4) + 5 * (5 * (k : ℤ) - 5) := by
      push_cast
      ring
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_right ih 6) (dvd_mul_right 5 _)
