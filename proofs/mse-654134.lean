import OMAStatements.S_mse_654134
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_654134.main := by
  intro K V _ _ _ S₁ S₂
  exact Submodule.span_union S₁ S₂
