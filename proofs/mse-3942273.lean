import OMAStatements.S_mse_3942273
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3942273.main := by
  intro n hn
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < n := by linarith
  have hn0 : (n : ℝ) ≠ 0 := hpos.ne'
  have key : ((n : ℝ) + 1) ^ n ≤ (n : ℝ) ^ n * Real.exp 1 := by
    have h1 : (n : ℝ) + 1 = n * (1 + 1 / n) := by
      rw [mul_add, mul_one, mul_one_div_cancel hn0]
    have h2 : 1 + 1 / (n : ℝ) ≤ Real.exp (1 / n) := by
      linarith [Real.add_one_le_exp (1 / (n : ℝ))]
    rw [h1, mul_pow]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc (1 + 1 / (n : ℝ)) ^ n ≤ Real.exp (1 / n) ^ n := pow_le_pow_left₀ (by positivity) h2 n
      _ = Real.exp 1 := by rw [← Real.exp_nat_mul, mul_one_div_cancel hn0]
  have he : Real.exp 1 < 3 := by
    have := Real.exp_one_lt_d9
    norm_num at this
    linarith
  have h : ((n : ℝ) + 1) ^ n ≤ (n : ℝ) ^ (n + 1) := by
    rw [pow_succ]
    calc ((n : ℝ) + 1) ^ n ≤ (n : ℝ) ^ n * Real.exp 1 := key
      _ ≤ (n : ℝ) ^ n * n := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  exact_mod_cast h
