import OMAStatements.S_mse_1050522
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1050522.main := by
  intro X Y x
  exact ⟨(Equiv.prodUnique X ({x} : Set Y)).symm⟩
