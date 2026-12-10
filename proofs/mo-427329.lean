import OMAStatements.S_mo_427329
import Mathlib

-- Problem: mo-427329
-- Upstream: https://mathoverflow.net/questions/427329
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


theorem OMA.solution : type_of% @OMA.S_mo_427329.main := by
  intro f hf _ _ _ _ p
  exact (hf.contDiffAt (x := p)).analyticAt
