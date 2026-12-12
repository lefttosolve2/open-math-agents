import OMAStatements.S_mse_86279
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_86279.main := by
  intro F R _ _ _ φ h
  exact ⟨φ.injective, h⟩
