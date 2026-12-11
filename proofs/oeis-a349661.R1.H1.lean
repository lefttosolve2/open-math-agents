import OMAReductions.R_oeis_a349661_R1

theorem OMA.solution : OMA.R_oeis_a349661_R1.H1 := by
  have : ∀ n < 201, 0 < n → ∃ w < 5, ∃ x < 4, ∃ y < 15, ∃ z < 21, 2 * x ^ 4 + 2 * y ^ 2 + z ^ 2 + 4 ^ w = 2 * n := by
    decide +kernel
  intro n hn h
  obtain ⟨w, -, x, -, y, -, z, -, e⟩ := this n (by omega) h
  exact ⟨x, y, z, w, e⟩
