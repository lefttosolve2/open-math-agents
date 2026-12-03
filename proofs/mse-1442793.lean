import OMAStatements.S_mse_1442793
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1442793.main := by
  intro x y z
  exact ⟨x ^ 2 + y ^ 2 + z ^ 2 + x * y + y * z + z * x, by ring⟩
