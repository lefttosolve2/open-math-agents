import OMAStatements.S_mse_1608106
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1608106.main := by
  intro a b ha hb
  obtain ⟨ha1, ha2⟩ := abs_le.mp ha
  obtain ⟨hb1, hb2⟩ := abs_le.mp hb
  have ha3 : a ^ 2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.2 ha2) (by linarith : (0 : ℝ) ≤ a + 1)]
  have hb3 : b ^ 2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.2 hb2) (by linarith : (0 : ℝ) ≤ b + 1)]
  nlinarith [mul_nonneg (by nlinarith [sq_nonneg b] : (0 : ℝ) ≤ 1 - a ^ 2 + b ^ 2) (by nlinarith [sq_nonneg a] : (0 : ℝ) ≤ 1 + a ^ 2 - b ^ 2)]
