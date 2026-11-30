import OMAStatements.S_mo_132409

theorem OMA.solution : type_of% @OMA.S_mo_132409.main := by
  intro a b c
  constructor
  · intro h
    have h1 := min_le_left a (a + b)
    have h2 := min_le_right a (a + b)
    have h3 := min_choice a (a + b)
    rw [h] at h1 h2 h3
    exact ⟨h1, h2, h3.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)⟩
  · rintro ⟨h1, h2, h3 | h3⟩
    · rw [min_eq_left (by linarith)]
      exact h3
    · rw [min_eq_right (by linarith)]
      exact h3