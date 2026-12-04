import OMAStatements.S_mo_265544
import Mathlib

-- Problem: mo-265544, -1 is a square modulo a prime p iff p is not 3 mod 4
-- Upstream: formal-conjectures statements/mo-265544.lean:0 (declaration OMA.S_mo_265544.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_265544.main := by
  intro p hp
  haveI : Fact p.Prime := ⟨hp⟩
  exact ZMod.exists_sq_eq_neg_one_iff
