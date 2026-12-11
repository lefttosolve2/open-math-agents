import OMAStatements.S_mse_3031910
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3031910.main := by
  intro a b
  unfold Int.ModEq
  omega
