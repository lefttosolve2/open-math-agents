import OMAStatements.S_mse_2204715
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2204715.main := by
  intro n r h
  exact Nat.choose_symm h
