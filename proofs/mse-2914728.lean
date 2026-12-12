import OMAStatements.S_mse_2914728
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2914728.main := by
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 6))
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  have hx : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : (0 : ℝ) < 2 * (n : ℝ) ^ 2 + n - 1 := by nlinarith
  have h4 : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have h8 : 2 * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by nlinarith [mul_le_mul_of_nonneg_left hx (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2)]
  rw [le_div_iff₀ hd]
  nlinarith
