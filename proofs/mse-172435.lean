import OMAStatements.S_mse_172435
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_172435.main := by
  intro n
  have h : n ^ 2 + n = n * (n + 1) := by ring
  rw [h]
  exact Nat.even_mul_succ_self n
