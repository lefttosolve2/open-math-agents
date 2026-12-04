import OMAStatements.S_mo_265564
import Mathlib

-- Problem: mo-265564, the ring of integers of a number field is a Dedekind domain
-- Upstream: formal-conjectures statements/mo-265564.lean:0 (declaration OMA.S_mo_265564.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_265564.main := by
  intro K _ _
  infer_instance
