import OMAStatements.S_mo_402600
import Mathlib

-- Problem: mo-402600, quadratic reciprocity for the Jacobi symbol
-- Upstream: formal-conjectures statements/mo-402600.lean:0 (declaration OMA.S_mo_402600.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_402600.main := by
  intro a b ha hb
  exact jacobiSym.quadratic_reciprocity ha hb
