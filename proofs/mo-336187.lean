import OMAStatements.S_mo_336187

theorem OMA.solution : type_of% @OMA.S_mo_336187.main := by
  intro M
  dsimp
  constructor
  · rintro ⟨hs, hi⟩
    have h01 := hi ![(1 : ℂ), 0] ![1, 0] ![0, 1]
    have h10 := hs ![(1 : ℂ), 0] ![0, 1]
    have h11 := hi ![(1 : ℂ), 0] ![0, 1] ![0, 1]
    simp at h01 h10 h11
    exact ⟨h01.symm, h10.symm.trans h01.symm, h11⟩
  · rintro ⟨h01, h10, h11⟩
    constructor
    · intro u v
      simp [h01, h10, h11]
      ring
    · intro u v w
      simp [h01, h10, h11]
