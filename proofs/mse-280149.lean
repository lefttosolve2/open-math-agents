import OMAStatements.S_mse_280149
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_280149.main := by
  intro E _ _ S T
  exact sup_le (Submodule.orthogonal_le inf_le_left) (Submodule.orthogonal_le inf_le_right)
