import OMAStatements.S_mo_100776
import Mathlib

-- Problem: mo-100776, the fundamental theorem of algebra
-- Upstream: formal-conjectures statements/mo-100776.lean:0 (declaration OMA.S_mo_100776.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_100776.main := by
  intro f hf
  exact Complex.exists_root hf
