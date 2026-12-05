import OMAStatements.S_mse_4886935
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4886935.main := by
  intro x y z hx hy hz h
  have e : (1 + x ^ 2) * (1 + y ^ 2) * (1 + z ^ 2) = (x + y + z - x * y * z) ^ 2 + (x * y + y * z + z * x - 1) ^ 2 := by ring
  rw [e, h]
  nlinarith [sq_nonneg (x + y + z - x * y * z)]
