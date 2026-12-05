import OMAStatements.S_mse_683443
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_683443.main := by
  intro D _ f g h
  apply le_ciInf
  intro y
  apply ciSup_le
  intro x
  exact h x y
