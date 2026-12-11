import OMAStatements.S_mse_1630521
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1630521.main := by
  intro α A B h x hx
  rw [← h]
  exact Or.inl hx
