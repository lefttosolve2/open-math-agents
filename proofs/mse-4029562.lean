import OMAStatements.S_mse_4029562
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4029562.main := by
  intro G1 G2 _ _ f H
  exact ⟨H.map f, Subgroup.coe_map f H⟩
