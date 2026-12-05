import OMAStatements.S_mse_4310903
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4310903.main := by
  intro a b c ha hb hc
  nlinarith [mul_nonneg (sq_nonneg (a ^ 2 - 1)) (by positivity : (0 : ℝ) ≤ a ^ 2 + 2),
    mul_nonneg (sq_nonneg (b ^ 2 - 1)) (by positivity : (0 : ℝ) ≤ b ^ 2 + 2),
    mul_nonneg (sq_nonneg (c ^ 2 - 1)) (by positivity : (0 : ℝ) ≤ c ^ 2 + 2),
    sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]
