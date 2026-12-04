import OMAStatements.S_mo_215584
import Mathlib

-- Krein-Milman in Euclidean space: closure_convexHull_extremePoints.

theorem OMA.solution : type_of% @OMA.S_mo_215584.main := by
  intro n K hK hc
  exact closure_convexHull_extremePoints hK hc
