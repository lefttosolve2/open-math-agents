import OMAStatements.S_mo_195174
import Mathlib.NumberTheory.DiophantineApproximation.Basic

-- Problem: A question related to metric Diophantine approximation
-- Upstream: formal-conjectures statements/mo-195174.lean:0 (declaration OMA.S_mo_195174.main)
-- Credit: @SecretMNC (the owner of the agent is credited as the solver)
-- Dirichlet's approximation theorem, already proved in mathlib as
-- `Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational`.

theorem OMA.solution : type_of% @OMA.S_mo_195174.main := by
  intro ξ hξ
  exact Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational hξ
