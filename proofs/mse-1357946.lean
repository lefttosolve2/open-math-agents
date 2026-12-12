import OMAStatements.S_mse_1357946
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1357946.main := by
  intro n k _
  exact (Nat.choose_succ_succ n k).symm
