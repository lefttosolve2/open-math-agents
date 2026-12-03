import OMAStatements.S_mo_132854

theorem OMA.solution : type_of% @OMA.S_mo_132854.main := by
  intro E F _ _ _ _ J K ω η hω hη jω kη
  refine ⟨?_, fun e₁ e₂ f₁ f₂ => by rw [jω, kη]⟩
  intro e f h
  have nonnegω : 0 ≤ ω e (J e) := by
    by_cases he : e = 0
    · simp [he]
    · exact (hω e he).le
  have nonnegη : 0 ≤ η f (K f) := by
    by_cases hf : f = 0
    · simp [hf]
    · exact (hη f hf).le
  rcases h with he | hf
  · exact add_pos_of_pos_of_nonneg (hω e he) nonnegη
  · exact add_pos_of_nonneg_of_pos nonnegω (hη f hf)
