import OMAStatements.S_mse_1124812
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1124812.main := by
  intro a b c ha hb hc hab hbc hac
  have e : (a + b + c) * (1 / a + 1 / b + 1 / c) = 9 + (c * (a - b) ^ 2 + a * (b - c) ^ 2 + b * (c - a) ^ 2) / (a * b * c) := by
    field_simp
    ring
  have h0 : a - b ≠ 0 := sub_ne_zero.2 hab
  have h1 : 0 < (a - b) ^ 2 := by positivity
  have hpos : 0 < c * (a - b) ^ 2 + a * (b - c) ^ 2 + b * (c - a) ^ 2 := by
    nlinarith [mul_pos hc h1, mul_nonneg ha.le (sq_nonneg (b - c)), mul_nonneg hb.le (sq_nonneg (c - a))]
  rw [e]
  have h2 := div_pos hpos (by positivity : (0 : ℝ) < a * b * c)
  linarith
