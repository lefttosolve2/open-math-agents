import OMAStatements.S_mse_1145506
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1145506.main := by
  intro x y h1 h2
  have q7 : 0 ≤ 7 * x ^ 2 - 10 * x * y + 7 * y ^ 2 := by nlinarith [sq_nonneg (x - y), sq_nonneg (x + y)]
  have lo : 2 / 9 * (x ^ 2 - x * y + y ^ 2) ^ 2 ≤ x ^ 4 + y ^ 4 := by
    nlinarith [mul_nonneg (sq_nonneg (x + y)) q7]
  have hi : x ^ 4 + y ^ 4 ≤ 2 * (x ^ 2 - x * y + y ^ 2) ^ 2 := by
    nlinarith [sq_nonneg ((x - y) ^ 2)]
  constructor
  · nlinarith
  · nlinarith
