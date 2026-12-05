import OMAStatements.S_mse_406576
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_406576.main := by
  intro x y a hx0 hx1 hy0 hy1 ha0 ha1 h
  have hp : Real.log x < 0 := Real.log_neg hx0 hx1
  have hq : Real.log y < 0 := Real.log_neg hy0 hy1
  have hL : Real.log a ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one ha0 ha1
  rw [Real.logb, Real.logb, Real.logb, Real.log_mul hx0.ne' hy0.ne'] at h
  rw [div_add_div _ _ hp.ne hq.ne, ← mul_div_assoc, div_eq_div_iff (mul_ne_zero hp.ne hq.ne) (add_neg hp hq).ne] at h
  have e : Real.log a * (Real.log x - Real.log y) ^ 2 = 0 := by linear_combination h
  rcases mul_eq_zero.1 e with h0 | h0
  · exact absurd h0 hL
  · have hpq : Real.log x = Real.log y := by nlinarith [pow_eq_zero_iff (n := 2) (two_ne_zero) |>.1 h0]
    rw [← Real.exp_log hx0, ← Real.exp_log hy0, hpq]
