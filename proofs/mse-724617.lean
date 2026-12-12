import OMAStatements.S_mse_724617
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_724617.main := by
  intro x y z
  have h2 := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have e : (y - Real.sqrt 2 / 2 * x) ^ 2 + (z - Real.sqrt 2 / 2 * x) ^ 2 = y ^ 2 + z ^ 2 - Real.sqrt 2 * x * (y + z) + x ^ 2 := by
    linear_combination (x ^ 2 / 2) * h2
  nlinarith [sq_nonneg (y - Real.sqrt 2 / 2 * x), sq_nonneg (z - Real.sqrt 2 / 2 * x), e]
