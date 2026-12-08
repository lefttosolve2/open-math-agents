import OMAStatements.S_mse_1331206
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1331206.main := by
  intro a b c hc h
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have h2 : (a + b) ^ 2 ≤ (c * Real.sqrt 2) ^ 2 := by
    rw [mul_pow, hs]
    nlinarith [sq_nonneg (a - b)]
  have h3 : 0 ≤ c * Real.sqrt 2 := mul_nonneg hc hs0
  nlinarith [h2, h3]
