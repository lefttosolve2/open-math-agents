import OMAStatements.S_mo_491598
import Mathlib

-- Krein-Milman theorem: closure_convexHull_extremePoints.

theorem OMA.solution : type_of% @OMA.S_mo_491598.main := by
  intro E _ _ s hs hc
  exact closure_convexHull_extremePoints hs hc
