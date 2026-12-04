import OMAStatements.S_mse_233937
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_233937.main := by
  intro n
  induction n with
  | zero => norm_num
  | succ k ih =>
    have h2 : 7 ∣ 7 * 2 ^ (k + 2) + (3 ^ (2 * (k + 1) + 1) + 2 ^ (k + 1 + 2)) := by
      rw [show 7 * 2 ^ (k + 2) + (3 ^ (2 * (k + 1) + 1) + 2 ^ (k + 1 + 2)) = 9 * (3 ^ (2 * k + 1) + 2 ^ (k + 2)) by ring]
      exact Dvd.dvd.mul_left ih 9
    exact (Nat.dvd_add_right (dvd_mul_right 7 _)).mp h2
