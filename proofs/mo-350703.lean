import OMAStatements.S_mo_350703

theorem OMA.solution : type_of% @OMA.S_mo_350703.main := by
  intro a b c d h
  have h1 := h 1 0
  have h2 := h 0 1
  have h3 := h 1 1
  simp at h1 h2 h3
  have h3' : a * d + b * c = 1 := by
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> subst h1 <;> subst h2 <;> linarith
  rcases h1 with ha | hc
  · subst ha
    have hbc : b * c = 1 := by linarith
    have hb : b ≠ 0 := by rintro rfl; simp at hbc
    have hd : d = 0 := (h2.resolve_left hb)
    exact Or.inr ⟨rfl, hd, hbc⟩
  · subst hc
    have had : a * d = 1 := by linarith
    have hd : d ≠ 0 := by rintro rfl; simp at had
    have hb : b = 0 := (h2.resolve_right hd)
    exact Or.inl ⟨hb, rfl, had⟩
