import OMAStatements.S_mo_297153

-- Problem: mo-297153
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_297153.main := by
  intro β n
  rw [Finset.sum_range_succ', add_comm]
  congr 1
  · simp
  · apply Finset.sum_congr rfl
    intro i _
    rw [← pow_mul, pow_succ']
