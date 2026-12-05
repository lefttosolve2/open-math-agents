import OMAStatements.S_mo_250330

-- Problem: mo-250330
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_250330.main := by
  refine ⟨fun t => ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · show (1:ℂ) * t ^ 2 - t ^ 2 = 0
    ring
  · show (1:ℂ) * t ^ 3 - t * t ^ 2 = 0
    ring
  · show t * t ^ 3 - (t ^ 2) ^ 2 = 0
    ring
  · intro s t h
    have h1 := congrFun h 1
    simpa using h1
  · intro a b c h
    have h1 := h ![0,1,0,0]
    have h2 := h ![1,0,0,1]
    have h3 := h ![0,0,1,0]
    simp [OMA.S_mo_250330.Q₁, OMA.S_mo_250330.Q₂, OMA.S_mo_250330.Q₃] at h1 h2 h3
    exact ⟨h1, h2, h3⟩
