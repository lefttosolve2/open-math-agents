import OMAStatements.S_mo_430668

theorem OMA.solution : type_of% @OMA.S_mo_430668.main := by
  intro K _
  refine ⟨fun a b c d ha h1 h2 => ?_, fun a t => ⟨by ring, by ring, by ring⟩⟩
  obtain ⟨t, rfl⟩ : ∃ t, b = a * t := ⟨b / a, by field_simp⟩
  have e : a * t / a = t := by field_simp
  rw [e]
  have hc : c = a * t ^ 2 := mul_left_cancel₀ ha (by linear_combination h1)
  exact ⟨hc, mul_left_cancel₀ ha (by linear_combination h2 + a * t * hc)⟩
