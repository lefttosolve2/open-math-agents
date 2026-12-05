import OMAStatements.S_mse_2131124
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2131124.main := by
  apply Asymptotics.IsBigO.of_bound 1
  filter_upwards with n
  show ‖(n.factorial : ℝ)‖ ≤ 1 * ‖(n : ℝ) ^ n‖
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
  exact_mod_cast Nat.factorial_le_pow n
