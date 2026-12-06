import OMAStatements.S_mo_335201

theorem OMA.solution : type_of% @OMA.S_mo_335201.main := by
  intro A B _ s d₀ d₁ ba bb h₀ h₁ hs h a b
  have hh := h (d₀ a) b
  rw [hs, hs, h₀ a, h₀ b, h₁ b] at hh
  apply add_left_cancel (a := ba a b)
  simpa only [add_zero] using hh.symm
