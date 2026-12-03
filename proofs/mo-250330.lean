import OMAStatements.S_mo_250330

-- Problem: Transversality of quadrics containing a projective curve
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_250330.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_250330.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro t
    refine ⟨?_, ?_, ?_⟩
    · simp [OMA.S_mo_250330.Q₁]
    · simp [OMA.S_mo_250330.Q₂]
      ring
    · simp [OMA.S_mo_250330.Q₃]
      ring
  · intro s t h
    have h1 := congrFun h 1
    simpa using h1
  · intro a b c h
    have h1 := h ![0, 1, 0, 0]
    have h2 := h ![0, 0, 1, 0]
    have h3 := h ![1, 0, 0, 1]
    simp [OMA.S_mo_250330.Q₁, OMA.S_mo_250330.Q₂, OMA.S_mo_250330.Q₃] at h1 h2 h3
    exact ⟨h1, h3, h2⟩
