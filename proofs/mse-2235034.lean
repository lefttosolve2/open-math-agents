import OMAStatements.S_mse_2235034
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2235034.main := by
  intro n hn
  calc 3 * n ^ 2 ≤ n * n ^ 2 := Nat.mul_le_mul_right _ hn
    _ = n ^ 3 := by ring
