import OMAStatements.S_mo_132854

theorem OMA.solution : type_of% @OMA.S_mo_132854.main := by
  intro E F _ _ _ _ J K ω η hω hη hJ hK
  refine ⟨?_, ?_⟩
  · intro e f h
    have he : 0 ≤ ω e (J e) := by
      by_cases h0 : e = 0
      · simp [h0]
      · exact (hω e h0).le
    have hf : 0 ≤ η f (K f) := by
      by_cases h0 : f = 0
      · simp [h0]
      · exact (hη f h0).le
    rcases h with h | h
    · linarith [hω e h]
    · linarith [hη f h]
  · intro e₁ e₂ f₁ f₂
    rw [hJ, hK]
