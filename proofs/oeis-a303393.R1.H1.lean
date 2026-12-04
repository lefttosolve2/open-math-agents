import OMAReductions.R_oeis_a303393_R1

theorem OMA.solution : OMA.R_oeis_a303393_R1.H1 := by
  have h : ∀ n < 301, 1 < n → ∃ x < 25, ∃ y < 4, ∃ u < 25, ∃ v < 4,
      n = x * (x + 1) / 2 + 5 ^ y + (u * (u + 1) / 2 + 5 ^ v) := by
    decide +kernel
  intro n hn h1
  obtain ⟨x, -, y, -, u, -, v, -, e⟩ := h n (by omega) h1
  exact ⟨_, _, ⟨x, y, rfl⟩, ⟨u, v, rfl⟩, e⟩
