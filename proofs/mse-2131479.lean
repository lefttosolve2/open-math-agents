import OMAStatements.S_mse_2131479
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2131479.main := by
  have hr : ‖(1 / 3 : ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (by norm_num)]
    norm_num
  have h := hasSum_coe_mul_geometric_of_norm_lt_one hr
  have e : (1 / 3 : ℝ) / (1 - 1 / 3) ^ 2 = 3 / 4 := by norm_num
  rw [e] at h
  have hf : (fun n : ℕ => (n : ℝ) / 3 ^ n) = fun n : ℕ => (n : ℝ) * (1 / 3) ^ n := by
    funext n
    rw [div_pow, one_pow, mul_one_div]
  rw [hf]
  exact h
