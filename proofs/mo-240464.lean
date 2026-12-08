import OMAStatements.S_mo_240464

theorem OMA.solution : type_of% @OMA.S_mo_240464.main := by
  intro a b c d e f g h h1 h2
  by_contra hc
  push Not at hc
  obtain ⟨hg, hh⟩ := hc
  apply h2
  have hac : a ≠ 0 ∨ c ≠ 0 := by
    by_contra hz
    push Not at hz
    apply h1
    rw [hz.1, hz.2]
    ring
  rcases hac with ha | hc'
  · apply mul_left_cancel₀ ha
    linear_combination e * hh - f * hg
  · apply mul_left_cancel₀ hc'
    linear_combination (-h) * hg + g * hh
