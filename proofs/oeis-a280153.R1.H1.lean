import OMAReductions.R_oeis_a280153_R1

theorem OMA.solution : OMA.R_oeis_a280153_R1.H1 := by
  have : ∀ n < 201, 1 < n → ∃ x < 6, ∃ y < 5, ∃ z < 15, ∃ k < 4, 0 < x ∧ n = x ^ 3 + 2 * y ^ 3 + z ^ 2 + 4 ^ k := by
    decide +kernel
  intro n hn h
  obtain ⟨x, -, y, -, z, -, k, -, e⟩ := this n (by omega) h
  exact ⟨x, y, z, k, e⟩
