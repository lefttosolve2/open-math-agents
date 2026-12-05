import OMAStatements.S_mse_91223
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_91223.main := by
  intro n k h
  exact (Nat.choose_symm h).symm
