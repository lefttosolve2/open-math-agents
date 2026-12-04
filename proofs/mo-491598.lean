import OMAStatements.S_mo_491598
import Mathlib.Analysis.Convex.KreinMilman

theorem OMA.solution : type_of% @OMA.S_mo_491598.main := by
  intro E _ _ s hsCompact hsConvex
  exact closure_convexHull_extremePoints hsCompact hsConvex
