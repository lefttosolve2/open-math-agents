import OMAStatements.S_mse_1300925
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1300925.main := by
  intro α P h x hx
  exact h ⟨x, hx⟩
