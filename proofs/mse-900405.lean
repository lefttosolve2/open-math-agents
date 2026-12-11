import OMAStatements.S_mse_900405
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_900405.main := by
  intro n hn h
  have e : n ^ 2 * (n - 6) = 2 := by linear_combination -1 * h
  rcases le_or_gt n 6 with h6 | h6
  · nlinarith [mul_nonneg (sq_nonneg n) (by linarith : (0 : ℤ) ≤ 6 - n)]
  · have h49 : 49 ≤ n ^ 2 := by nlinarith
    nlinarith [mul_nonneg (sq_nonneg n) (by linarith : (0 : ℤ) ≤ n - 7)]
