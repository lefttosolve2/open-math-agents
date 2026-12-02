import OMAStatements.S_mse_64996
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_64996.main := by
  intro n c
  exact (Nat.choose_succ_succ n c).symm
