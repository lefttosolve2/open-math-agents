import OMAStatements.S_mse_155637
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_155637.main := by
  have h : ∀ n : ℕ, 25 ∣ 4 ^ (2 * n) + 10 * n - 1 := by
    intro n
    induction n with
    | zero => norm_num
    | succ k ih =>
      have hp : 0 < 4 ^ (2 * k) := by positivity
      have e : 4 ^ (2 * (k + 1)) = 16 * 4 ^ (2 * k) := by ring
      rw [e]
      omega
  exact fun n _ => h n
