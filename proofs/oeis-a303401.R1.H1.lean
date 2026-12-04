import OMAReductions.R_oeis_a303401_R1

-- Credit: another contributor

/-- Witnesses exist with `a < 6`, `b < 12`, `c, d < 5`, so the bounded statement is decided by the kernel. -/
theorem OMA.solution : OMA.R_oeis_a303401_R1.H1 := by
  have : ∀ n < 201, 1 < n → ∃ a < 6, ∃ b < 12, ∃ c < 5, ∃ d < 5,
      a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = n := by
    decide +kernel
  intro n hn h
  obtain ⟨a, -, b, -, c, -, d, -, e⟩ := this n (by omega) h
  exact ⟨a, b, c, d, e⟩
