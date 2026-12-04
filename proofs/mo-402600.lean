import OMAStatements.S_mo_402600

-- Problem: Efficient computation of "higher order" Jacobi symbols
-- Credit: @Heroic297 (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_402600.main := by
  exact fun a b a_1 a_2 => jacobiSym.quadratic_reciprocity a_1 a_2
