import OMAStatements.S_mse_1375531
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1375531.main := by
  have ha2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hb2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have ha0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hb0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have ha : 1.4 < Real.sqrt 2 := by nlinarith
  have hb : Real.sqrt 3 < 1.75 := by nlinarith
  have hab : Real.sqrt 2 < Real.sqrt 3 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hd1 : 1 + Real.sqrt 2 + Real.sqrt 3 ≠ 0 := (by linarith : (0 : ℝ) < 1 + Real.sqrt 2 + Real.sqrt 3).ne'
  have hd2 : 1 - Real.sqrt 2 + Real.sqrt 3 ≠ 0 := (by linarith : (0 : ℝ) < 1 - Real.sqrt 2 + Real.sqrt 3).ne'
  have hd3 : 1 + Real.sqrt 2 - Real.sqrt 3 ≠ 0 := (by linarith : (0 : ℝ) < 1 + Real.sqrt 2 - Real.sqrt 3).ne'
  have hd4 : 1 - Real.sqrt 2 - Real.sqrt 3 ≠ 0 := (by linarith : 1 - Real.sqrt 2 - Real.sqrt 3 < 0).ne
  have h12 : 1 / (1 + Real.sqrt 2 + Real.sqrt 3) + 1 / (1 - Real.sqrt 2 + Real.sqrt 3) = 1 := by
    rw [div_add_div _ _ hd1 hd2, div_eq_iff (mul_ne_zero hd1 hd2)]
    linear_combination ha2 - hb2
  have h34 : 1 / (1 + Real.sqrt 2 - Real.sqrt 3) + 1 / (1 - Real.sqrt 2 - Real.sqrt 3) = 1 := by
    rw [div_add_div _ _ hd3 hd4, div_eq_iff (mul_ne_zero hd3 hd4)]
    linear_combination ha2 - hb2
  linarith
