import OMAStatements.S_mse_2521845
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2521845.main := by
  intro n
  rw [sq, ← Nat.mul_sub_one]
  exact Nat.even_mul_pred_self n
