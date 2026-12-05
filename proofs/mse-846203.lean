import OMAStatements.S_mse_846203
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_846203.main := by
  intro α h
  have h1 : 4 * α ^ 3 - 3 * α = -1 / 2 - α := by linear_combination (α - 1 / 2) * h
  refine ⟨h1, ?_⟩
  rw [h1]
  linear_combination h
