import OMAStatements.S_mse_2378979
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2378979.main := by
  intro k a b ha hb
  by_contra hab
  have h1 : (a - b) * (a ^ 2 + a * b + b ^ 2 - 24) = 0 := by linear_combination ha - hb
  rcases mul_eq_zero.mp h1 with h | h
  · exact hab (by linarith)
  · have e : a ^ 2 + a * b + b ^ 2 = 24 := by linarith
    have hb1 : b ≤ 5 := by nlinarith [sq_nonneg (2 * a + b)]
    have hb2 : -5 ≤ b := by nlinarith [sq_nonneg (2 * a + b)]
    have ha1 : a ≤ 5 := by nlinarith [sq_nonneg (a + 2 * b)]
    have ha2 : -5 ≤ a := by nlinarith [sq_nonneg (a + 2 * b)]
    interval_cases a <;> interval_cases b <;> norm_num at e
