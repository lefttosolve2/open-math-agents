import OMAStatements.S_mse_1612256
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1612256.main := by
  intro n hn
  have hx : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h3n : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (1 + 1 / (n : ℝ)) ^ n ≤ Real.exp 1 := by
    calc (1 + 1 / (n : ℝ)) ^ n ≤ (Real.exp (1 / (n : ℝ))) ^ n :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (n : ℝ))]) _
      _ = Real.exp 1 := by rw [← Real.exp_nat_mul, mul_one_div_cancel hx.ne']
  have h2 := Real.exp_one_lt_d9
  have h3 : ((n : ℝ) + 1) ^ n = (n : ℝ) ^ n * (1 + 1 / (n : ℝ)) ^ n := by
    rw [← mul_pow, mul_add, mul_one, mul_one_div_cancel hx.ne']
  have key : ((n : ℝ) + 1) ^ n < (n : ℝ) ^ (n + 1) := by
    rw [h3, pow_succ]
    exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
  exact_mod_cast key
