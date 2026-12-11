import OMAStatements.S_mse_2811762
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2811762.main := by
  have h1 : Real.log 999 + Real.log 1001 < 2 * Real.log 1000 := by
    rw [← Real.log_mul (by norm_num) (by norm_num), show 2 * Real.log 1000 = Real.log (1000 ^ 2) by
      rw [Real.log_pow]; norm_num]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have p1 : 0 < Real.log 999 := Real.log_pos (by norm_num)
  have p2 : 0 < Real.log 1000 := Real.log_pos (by norm_num)
  have p3 : 0 < Real.log 1001 := Real.log_pos (by norm_num)
  unfold Real.logb
  rw [div_lt_div_iff₀ p2 p1]
  nlinarith [sq_nonneg (Real.log 999 - Real.log 1001),
    mul_pos (sub_pos.2 h1) (by linarith : (0 : ℝ) < 2 * Real.log 1000 + Real.log 999 + Real.log 1001)]
