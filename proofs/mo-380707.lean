import OMAStatements.S_mo_380707

theorem OMA.solution : type_of% @OMA.S_mo_380707.main := by
  intro α β hα hirr h
  have hβ : β < 0 := by
    by_contra hb
    push_neg at hb
    rcases hb.lt_or_eq with hb | hb
    · have : 0 < 1 / β := by positivity
      linarith
    · subst hb
      simp at h
      linarith
  refine ⟨hβ, ?_⟩
  rintro ⟨q, hq⟩
  apply hirr
  refine ⟨-(q + 1 / q), ?_⟩
  push_cast
  rw [hq]
  linarith
