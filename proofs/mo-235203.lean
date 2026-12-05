import OMAStatements.S_mo_235203

-- Problem: mo-235203
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_235203.main := by
  refine ⟨fun a => isUnit_iff_ne_zero.2 (fun h => ?_), fun z => ⟨fun h => ?_, fun h a u hu => ?_⟩⟩
  · have := congrArg Complex.re h
    simp at this
  · by_contra hz
    have h1 := h 1 (-z) (isUnit_iff_ne_zero.2 (neg_ne_zero.2 hz))
    simp at h1
  · rw [h]; simpa using hu
