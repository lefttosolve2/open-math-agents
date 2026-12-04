import OMAStatements.S_mo_211839

theorem OMA.solution : type_of% @OMA.S_mo_211839.main := by
  intro a b c ha hb hc
  refine ⟨![0, 0, a, b], ![0, -1, 0, c / a], fun s t h => ?_, by simp, by simp, by simp, by simp, by simp, ?_⟩
  · have h1 := h 1
    have h2 := h 2
    simp at h1 h2
    exact ⟨by simpa [ha] using h2, by simpa using h1⟩
  · simp
    field_simp
