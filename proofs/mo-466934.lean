import OMAStatements.S_mo_466934
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_466934.main := by

  intro s r
  have hs := Real.sin_sq_add_cos_sq s
  have hr := Real.sin_sq_add_cos_sq r
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, Real.hasDerivAt_sin r⟩
  · linear_combination (Real.cos r) ^ 2 * hs + hr
  · linear_combination (Real.cos r) ^ 2 * hs
  · linear_combination (Real.sin r) ^ 2 * hs + hr
  · ring
  · exact ((Real.hasDerivAt_cos s).const_mul (Real.cos r)).congr_deriv (by ring)
  · exact (Real.hasDerivAt_sin s).const_mul (Real.cos r)
  · exact (Real.hasDerivAt_cos r).mul_const (Real.cos s)
  · exact (Real.hasDerivAt_cos r).mul_const (Real.sin s)
