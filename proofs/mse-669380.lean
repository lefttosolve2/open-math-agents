import OMAStatements.S_mse_669380
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_669380.main := by
  intro n hn
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < n := by linarith
  have e1 : (1 + 1 / (n : ℝ)) ^ n ≤ Real.exp (n * (1 / (n : ℝ))) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (n : ℝ))]) n
  rw [mul_one_div_cancel hpos.ne'] at e1
  have e3 : Real.exp 1 < 3 := by
    have := Real.exp_one_lt_d9
    norm_num at this
    linarith
  linarith
