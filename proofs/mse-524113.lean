import OMAStatements.S_mse_524113
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_524113.main := by
  intro m n
  exact Nat.mul_comm m n
