import OMAStatements.S_mse_1763587
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1763587.main := by
  intro F E _ _ _ _
  exact Field.exists_primitive_element_of_finite_top F E
