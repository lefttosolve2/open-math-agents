import OMAStatements.S_mse_4611737
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4611737.main := by
  intro x
  have e : x ^ 6 + x ^ 5 + 4 * x ^ 4 - 12 * x ^ 3 + 4 * x ^ 2 + x + 1 = (x - 1) ^ 2 * (x ^ 4 + 3 * x ^ 3 + 9 * x ^ 2 + 3 * x + 1) := by ring
  rw [e]
  apply mul_nonneg (sq_nonneg _)
  nlinarith [sq_nonneg (x ^ 2 + 3 / 2 * x), sq_nonneg (x + 2 / 9)]
