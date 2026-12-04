import OMAStatements.S_mse_191431
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_191431.main := by
  intro a b ha hb h
  have hs : 2 ≤ a + b := by nlinarith [sq_nonneg (a - b)]
  have h2 : a ^ 2 * b ^ 2 = 1 := by rw [← mul_pow, h]; norm_num
  have h3 : a * b ^ 2 = b := by rw [show a * b ^ 2 = (a * b) * b by ring, h, one_mul]
  have h4 : a ^ 2 * b = a := by rw [show a ^ 2 * b = (a * b) * a by ring, h, one_mul]
  rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [h, h2, h3, h4, mul_nonneg (sub_nonneg.2 hs) (by linarith : (0 : ℝ) ≤ 3 * (a + b) - 2)]
