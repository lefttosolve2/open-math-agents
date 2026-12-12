import OMAStatements.S_mse_1382988
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1382988.main := by
  intro a b ha hb
  have hu := Real.sq_sqrt (mul_pos ha hb).le
  have hv := Real.sq_sqrt (show (0:ℝ) ≤ (a ^ 2 + b ^ 2) / 2 by positivity)
  have u0 := Real.sqrt_nonneg (a * b)
  have v0 := Real.sqrt_nonneg ((a ^ 2 + b ^ 2) / 2)
  nlinarith [sq_nonneg (Real.sqrt (a * b) - Real.sqrt ((a ^ 2 + b ^ 2) / 2)), add_pos ha hb]
