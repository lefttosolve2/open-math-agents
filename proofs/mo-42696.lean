import OMAStatements.S_mo_42696
import Mathlib

-- Problem: mo-42696, the difference equation B_n(1 + x) = B_n(x) + n x^(n-1) for Bernoulli polynomials
-- Upstream: formal-conjectures statements/mo-42696.lean:0 (declaration OMA.S_mo_42696.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_42696.main := by
  intro n x
  exact Polynomial.bernoulli_eval_one_add n x
