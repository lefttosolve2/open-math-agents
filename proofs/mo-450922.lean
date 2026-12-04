import OMAStatements.S_mo_450922
import Mathlib

-- Problem: mo-450922, Catalan numbers are central binomial coefficients divided by n + 1
-- Upstream: formal-conjectures statements/mo-450922.lean:0 (declaration OMA.S_mo_450922.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_450922.main := by
  intro n
  exact catalan_eq_centralBinom_div n
