import OMAReductions.R_oeis_a306459_R1

theorem OMA.solution : OMA.R_oeis_a306459_R1.H1 := by
  have h : ∀ n < 201, ∃ w < 6, ∃ x < 10, ∃ y < 10, ∃ z < 10,
      w ^ 3 + (x + 2).choose 3 + (y + 2).choose 3 + (z + 2).choose 3 = n := by
    decide +kernel
  intro n hn
  obtain ⟨w, -, x, -, y, -, z, -, e⟩ := h n (by omega)
  exact ⟨w, x, y, z, e⟩
