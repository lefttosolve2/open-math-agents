import OMAStatements.S_mo_453356

-- Problem: mo-453356
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_453356.main := by
  intro a b h
  rcases h with h | h
  · exact ⟨0, a⁻¹, by rw [mul_inv_cancel₀ h]; ring⟩
  · exact ⟨-b⁻¹, 0, by rw [mul_neg, mul_inv_cancel₀ h]; ring⟩
