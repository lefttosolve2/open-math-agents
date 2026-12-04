import OMAStatements.S_mo_438524
import Mathlib

-- Problem: mo-438524, existence of a primitive root modulo a prime
-- Upstream: formal-conjectures statements/mo-438524.lean:0 (declaration OMA.S_mo_438524.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_438524.main := by
  intro p hp
  haveI : Fact p.Prime := ⟨hp⟩
  exact IsCyclic.exists_generator
