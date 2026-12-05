import OMAStatements.S_mo_433431

theorem OMA.solution : type_of% @OMA.S_mo_433431.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b h
    dsimp only at h
    omega
  · intro x
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨y, by omega⟩
    · rintro ⟨y, rfl⟩
      exact ⟨y, by omega⟩
  · intro hinj
    have h : (2 : ZMod 2) * 0 = 2 * 1 := by decide
    have h01 : (0 : ZMod 2) = 1 := hinj h
    exact absurd h01 (by decide)
