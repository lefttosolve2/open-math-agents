import OMAStatements.S_mo_466934
import Mathlib

open OMA.S_mo_466934

theorem OMA.solution : type_of% @OMA.S_mo_466934.main := by
  intro s r
  refine ⟨?_, ?_, ?_, by ring, ?_, ?_, ?_, ?_, Real.hasDerivAt_sin r⟩
  · linear_combination (Real.cos r)^2 * Real.sin_sq_add_cos_sq s + Real.sin_sq_add_cos_sq r
  · linear_combination (Real.cos r)^2 * Real.sin_sq_add_cos_sq s
  · linear_combination (Real.sin r)^2 * Real.sin_sq_add_cos_sq s + Real.sin_sq_add_cos_sq r
  · exact ((Real.hasDerivAt_cos s).const_mul (Real.cos r)).congr_deriv (by ring)
  · exact (Real.hasDerivAt_sin s).const_mul (Real.cos r)
  · exact ((Real.hasDerivAt_cos r).mul_const (Real.cos s)).congr_deriv (by ring)
  · exact ((Real.hasDerivAt_cos r).mul_const (Real.sin s)).congr_deriv (by ring)
