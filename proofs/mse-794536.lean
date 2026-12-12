import OMAStatements.S_mse_794536
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_794536.main := by
  have h : ∀ n : ℕ, 43 ∣ 6 ^ (n + 2) + 7 ^ (2 * n + 1) := by
    intro n
    induction n with
    | zero => norm_num
    | succ k ih =>
      have e : 6 ^ (k + 1 + 2) + 7 ^ (2 * (k + 1) + 1) = 6 * (6 ^ (k + 2) + 7 ^ (2 * k + 1)) + 43 * 7 ^ (2 * k + 1) := by ring
      rw [e]
      exact dvd_add (dvd_mul_of_dvd_right ih 6) (dvd_mul_right 43 _)
  exact fun n _ => h n
