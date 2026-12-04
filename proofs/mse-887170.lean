import OMAStatements.S_mse_887170
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_887170.main := by
  intro n hn
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < n := by linarith
  have hne : (n : ℝ) ≠ 0 := ne_of_gt hpos
  have h1 : ((n : ℝ) + 1) ^ n ≤ (n : ℝ) ^ n * Real.exp 1 := by
    have e : ((n : ℝ) + 1) = n * (1 + 1 / n) := by
      rw [mul_add, mul_one, mul_one_div_cancel hne]
    rw [e, mul_pow]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc (1 + 1 / (n : ℝ)) ^ n ≤ (Real.exp (1 / n)) ^ n := by
          apply pow_le_pow_left₀ (by positivity)
          linarith [Real.add_one_le_exp (1 / (n : ℝ))]
      _ = Real.exp 1 := by rw [← Real.exp_nat_mul, mul_one_div_cancel hne]
  have h2 : Real.exp 1 < n := by linarith [Real.exp_one_lt_d9]
  have hp : (0 : ℝ) < (n : ℝ) ^ n := by positivity
  have h3 : ((n : ℝ) + 1) ^ n < (n : ℝ) ^ (n + 1) := by
    rw [pow_succ]
    linarith [mul_lt_mul_of_pos_left h2 hp]
  exact_mod_cast h3
