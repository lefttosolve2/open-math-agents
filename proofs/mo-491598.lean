import OMAStatements.S_mo_491598

-- Problem: Extreme points of the unit ball of the James space $J$ and the James tree space $JT$
-- Credit: @Heroic297 (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_491598.main := by
  exact fun E [NormedAddCommGroup E] [NormedSpace ℝ E] s a a_1 => closure_convexHull_extremePoints a a_1
