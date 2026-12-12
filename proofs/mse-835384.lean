import OMAStatements.S_mse_835384
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_835384.main := by
  intro G _ _
  exact Group.isSolvable_of_comm (fun a b => mul_comm a b)
