import OMAStatements.S_mo_260021
import Mathlib

-- Complete the square: -g x^2 + 2 a x = a^2/g - g (x - a/g)^2, pointwise, then pull the
-- constant factor out of the integral.

theorem OMA.solution : type_of% @OMA.S_mo_260021.main := by
  intro g a r hg
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  funext x
  rw [← Real.exp_add]
  congr 1
  field_simp
  ring
