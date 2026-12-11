import OMAStatements.S_mse_829168
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_829168.main := by
  intro x hx
  have hx0 : 0 < x := by linarith
  have hr : ‖(1 / x : ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (by positivity), div_lt_one hx0]
    exact hx
  have h := tsum_coe_mul_geometric_of_norm_lt_one hr
  have e : (fun n : ℕ => (n : ℝ) / x ^ n) = (fun n : ℕ => (n : ℝ) * (1 / x) ^ n) := by
    ext n
    rw [one_div_pow, mul_one_div]
  rw [e, h]
  have hq : 0 < 1 - 1 / x := by
    rw [sub_pos, div_lt_one hx0]
    exact hx
  have hx1 : (0 : ℝ) < x - 1 := by linarith
  rw [div_eq_div_iff (pow_pos hq 2).ne' (pow_pos hx1 2).ne']
  have hinv : 1 / x * x = 1 := one_div_mul_cancel hx0.ne'
  linear_combination (x - 1 / x) * hinv
