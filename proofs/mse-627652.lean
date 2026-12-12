import OMAStatements.S_mse_627652
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_627652.main := by
  intro x y z h1 h2
  have a : (2 * y + x) ^ 2 + 3 * x ^ 2 = 4 := by linear_combination 4 * h1
  have b : (2 * y + z) ^ 2 + 3 * z ^ 2 = 64 := by linear_combination 4 * h2
  have idt : ((2 * y + x) ^ 2 + 3 * x ^ 2) * ((2 * y + z) ^ 2 + 3 * z ^ 2) =
      ((2 * y + x) * (2 * y + z) - 3 * x * z) ^ 2 + 3 * ((2 * y + x) * z + x * (2 * y + z)) ^ 2 := by ring
  rw [a, b] at idt
  have key : (x * y + y * z + z * x) ^ 2 ≤ 64 / 3 := by
    nlinarith [sq_nonneg ((2 * y + x) * (2 * y + z) - 3 * x * z)]
  nlinarith [key]
