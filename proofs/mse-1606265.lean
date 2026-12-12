import OMAStatements.S_mse_1606265
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1606265.main := by
  intro a b c ha hb hc
  have hX : 0 ≤ a * b * c * (a + b + c) := by positivity
  have hs := Real.sq_sqrt hX
  have hs0 := Real.sqrt_nonneg (a * b * c * (a + b + c))
  have hY : 0 < (a + b) * (a + c) := by positivity
  nlinarith [sq_nonneg (a * (a + b + c) - b * c)]
