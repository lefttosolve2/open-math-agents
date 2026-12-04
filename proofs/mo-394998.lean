import OMAStatements.S_mo_394998
import Mathlib

-- Problem: mo-394998, the Yoneda embedding is full and faithful
-- Upstream: formal-conjectures statements/mo-394998.lean:0 (declaration OMA.S_mo_394998.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_394998.main := by
  intro C _
  exact ⟨inferInstance, inferInstance⟩
