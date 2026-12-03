import OMAStatements.S_mo_355549
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_355549.main := by
  intro h hc x
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).neg
