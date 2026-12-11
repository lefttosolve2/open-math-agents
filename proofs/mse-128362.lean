import OMAStatements.S_mse_128362
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_128362.main := by
  intro n m hm hmn
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hn : (0 : ℝ) < n := by linarith
  have e1 : (1 + 1 / (n : ℝ)) ^ m ≤ Real.exp (m * (1 / (n : ℝ))) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (n : ℝ))]) m
  have e2 : Real.exp (m * (1 / (n : ℝ))) ≤ Real.exp 1 := by
    rw [Real.exp_le_exp, mul_one_div, div_le_one hn]
    exact hmn'
  have e3 : Real.exp 1 < 3 := by
    have := Real.exp_one_lt_d9
    norm_num at this
    linarith
  have e4 : ((n : ℝ) + 1) ^ m = (n : ℝ) ^ m * (1 + 1 / (n : ℝ)) ^ m := by
    rw [← mul_pow]
    congr 1
    rw [mul_add, mul_one, mul_one_div_cancel hn.ne']
  have hpow : 0 < (n : ℝ) ^ m := by positivity
  have key : ((n : ℝ) + 1) ^ m < (m : ℝ) * (n : ℝ) ^ m := by
    rw [e4]
    nlinarith [mul_lt_mul_of_pos_left (lt_of_le_of_lt (e1.trans e2) e3) hpow]
  exact_mod_cast key
