import OMAStatements.S_mo_425996

-- Problem: mo-425996
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_425996.main := by
  intro A _ _ χ f hχ t
  rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.addRight t) (fun k => χ k * f k)]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Equiv.coe_addRight]
  rw [hχ]
  ring
