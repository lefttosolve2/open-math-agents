import OMAStatements.S_mo_301947
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_301947.main := by
  have hS : OMA.S_mo_301947.S = ModularGroup.S := rfl
  have hT : OMA.S_mo_301947.T = ModularGroup.T := rfl
  rw [hS, hT]
  exact SpecialLinearGroup.SL2Z_generators
