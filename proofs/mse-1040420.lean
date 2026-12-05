import OMAStatements.S_mse_1040420
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1040420.main := by
  intro n hn
  have h3 : 3 ≤ n := hn
  nlinarith [Nat.mul_le_mul_right (n * n) h3, Nat.mul_le_mul_right n h3]
