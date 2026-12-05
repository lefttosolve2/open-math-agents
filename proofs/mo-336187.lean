import OMAStatements.S_mo_336187

theorem OMA.solution : type_of% @OMA.S_mo_336187.main := by
  intro M
  dsimp only
  constructor
  · rintro ⟨hs, hi⟩
    have h1 := hi ![1, 0] ![0, 1] ![1, 0]
    have h2 := hi ![1, 0] ![0, 1] ![0, 1]
    have h3 := hs ![1, 0] ![0, 1]
    simp at h1 h2 h3
    constructor
    · linear_combination (1 / 2 : ℂ) * h1 + (1 / 2 : ℂ) * h3
    constructor
    · linear_combination (1 / 2 : ℂ) * h1 - (1 / 2 : ℂ) * h3
    · exact h2
  · rintro ⟨h01, h10, h11⟩
    constructor
    · intro u v
      simp [h01, h10, h11]
      ring
    · intro u v w
      simp [h01, h10, h11]