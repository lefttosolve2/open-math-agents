import OMAStatements.S_mse_468506
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_468506.main := by
  intro x y z h1 h2 h3
  have e2 : x * y + y * z + z * x = 2 := by
    linear_combination (x + y + z + 3) / 2 * h1 - h2 / 2
  have e3 : x * y * z = -2 / 3 := by
    linear_combination h3 / 3 - (x ^ 2 + y ^ 2 + z ^ 2 - (x * y + y * z + z * x)) / 3 * h1 - h2 + e2
  linear_combination (x ^ 3 + y ^ 3 + z ^ 3) * h1 + 3 * h3 - (x ^ 2 + y ^ 2 + z ^ 2) * e2 - 2 * h2 + (x + y + z) * e3 - 2 / 3 * h1
