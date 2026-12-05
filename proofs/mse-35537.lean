import OMAStatements.S_mse_35537
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_35537.main := by
  intro P₁ P₂ h h2
  by_contra h1
  exact h2 (h h1)
