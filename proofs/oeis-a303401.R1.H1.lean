import OMAReductions.R_oeis_a303401_R1

theorem OMA.solution : OMA.R_oeis_a303401_R1.H1 := by
  have h : ∀ n < 201, 1 < n → ∃ a < 12, ∃ b < 12, ∃ c < 5, ∃ d < 5,
      a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = n := by
    decide +kernel
  intro n hn h1
  obtain ⟨a, -, b, -, c, -, d, -, e⟩ := h n (by omega) h1
  exact ⟨a, b, c, d, e⟩
