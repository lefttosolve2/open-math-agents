import OMAStatements.S_mo_87548

-- Problem: Catalan objects associated to a univariate polynomial
-- Credit: @Heroic297 (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_87548.main := by
  exact fun n => BinaryTree.treesOfNumNodesEq_card_eq_catalan n
