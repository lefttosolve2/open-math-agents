import OMAStatements.S_mo_235586

theorem OMA.solution : type_of% @OMA.S_mo_235586.main := by
  intro a b
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h 1 0 ⟨1, by norm_num⟩
    exact ⟨k, by linarith⟩
  · rintro ⟨k, rfl⟩ x y ⟨n, hn⟩
    refine ⟨k * n, ?_⟩
    push_cast
    linear_combination (k : ℝ) * hn
