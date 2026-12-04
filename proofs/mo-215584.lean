import OMAStatements.S_mo_215584

-- Problem: Algorithm to express a point from a H-polyhedron as convex combination of extreme points
-- Credit: @Heroic297 (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_215584.main := by
  exact fun n K a a_1 => closure_convexHull_extremePoints a a_1
