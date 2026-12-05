import OMAStatements.S_mo_25052

-- Problem: Constructive aspects of Caratheodory's theorem in convex analysis
-- Credit: @Heroic297 (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_25052.main := by
  exact fun n s => convexHull_eq_union
