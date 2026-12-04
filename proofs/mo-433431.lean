import OMAStatements.S_mo_433431

-- Problem: mo-433431
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_433431.main := by
  refine ⟨fun x y h => ?_, fun x => ?_, fun h => ?_⟩
  · have h' : 2 * x = 2 * y := h
    omega
  · rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨y, hy⟩; exact ⟨y, by push_cast at hy ⊢; omega⟩
    · rintro ⟨y, hy⟩; exact ⟨y, by push_cast at hy ⊢; omega⟩
  · have h1 := @h 0 1 (by decide)
    exact absurd h1 (by decide)
