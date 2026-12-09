import OMAStatements.S_mse_1793942
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1793942.main := by
  intro E _ u v
  have h1 := norm_add_le u v
  have h2 := norm_sub_le u v
  linarith
