import OMAStatements.S_mo_301947
import Mathlib

-- Problem: mo-301947
-- Upstream: https://mathoverflow.net/questions/301947
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_301947.main := by
  exact SpecialLinearGroup.SL2Z_generators
