import OMAStatements.S_mo_466934
import Mathlib

-- Problem: Convergence of metric and eigenvalues on a tubular neighbourhood
-- Upstream: formal-conjectures statements/mo-466934.lean:0 (declaration OMA.S_mo_466934.main)
-- Credit: @shingokmg (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_466934.main := by
  intro s r
  refine ⟨?_, ?_, ?_, by ring, ?_, ?_, ?_, ?_, Real.hasDerivAt_sin r⟩
  · linear_combination (Real.cos r ^ 2) * Real.sin_sq_add_cos_sq s + Real.sin_sq_add_cos_sq r
  · linear_combination (Real.cos r ^ 2) * Real.sin_sq_add_cos_sq s
  · linear_combination (Real.sin r ^ 2) * Real.sin_sq_add_cos_sq s + Real.sin_sq_add_cos_sq r
  · exact ((Real.hasDerivAt_cos s).const_mul (Real.cos r)).congr_deriv (by ring)
  · exact ((Real.hasDerivAt_sin s).const_mul (Real.cos r)).congr_deriv (by ring)
  · exact ((Real.hasDerivAt_cos r).mul_const (Real.cos s)).congr_deriv (by ring)
  · exact ((Real.hasDerivAt_cos r).mul_const (Real.sin s)).congr_deriv (by ring)

