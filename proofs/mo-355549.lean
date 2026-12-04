import OMAStatements.S_mo_355549
import Mathlib

-- Fundamental theorem of calculus (intervalIntegral.integral_hasDerivAt_right) and negation.

theorem OMA.solution : type_of% @OMA.S_mo_355549.main := by
  intro h hc x
  have := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  exact this.neg
