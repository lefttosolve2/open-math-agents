import OMAStatements.S_mo_263940
import Mathlib

-- Problem: mo-263940, the convergents of the continued fraction of a real number converge to it
-- Upstream: formal-conjectures statements/mo-263940.lean:0 (declaration OMA.S_mo_263940.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_263940.main := by
  intro v
  exact GenContFract.of_convergence v
