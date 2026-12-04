import OMAStatements.S_mo_239166

-- Problem: mo-239166
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_239166.main := by
  intro a
  have h : Nat.divisors 6 = {1, 2, 3, 6} := by decide
  rw [h]
  simp [Finset.sum_range_succ]
  ring
