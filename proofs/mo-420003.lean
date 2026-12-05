import OMAStatements.S_mo_420003

-- Problem: mo-420003
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_420003.main := by
  intro F
  by_contra h
  push_neg at h
  have hinj : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    by_contra hne
    exact h v hne hv
  have h2 := LinearMap.finrank_le_finrank_of_injective hinj
  simp at h2
