import OMAStatements.S_mo_466934
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_466934.main := by
  intro s r
  have hs := Real.sin_sq_add_cos_sq s
  have hr := Real.sin_sq_add_cos_sq r
  refine ⟨by linear_combination (Real.cos r) ^ 2 * hs + hr,
    by linear_combination (Real.cos r) ^ 2 * hs,
    by linear_combination (Real.sin r) ^ 2 * hs + hr, by ring, ?_, ?_, ?_, ?_, Real.hasDerivAt_sin r⟩
  · have h := (Real.hasDerivAt_cos s).const_mul (Real.cos r)
    rwa [mul_neg, ← neg_mul] at h
  · exact (Real.hasDerivAt_sin s).const_mul (Real.cos r)
  · exact (Real.hasDerivAt_cos r).mul_const (Real.cos s)
  · exact (Real.hasDerivAt_cos r).mul_const (Real.sin s)
