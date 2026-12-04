import OMAStatements.S_mo_195174
import Mathlib

-- Problem: mo-195174, Dirichlet: an irrational has infinitely many rational approximations within 1/q^2
-- Upstream: formal-conjectures statements/mo-195174.lean:0 (declaration OMA.S_mo_195174.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_195174.main := by
  intro ξ hξ
  exact Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational hξ
