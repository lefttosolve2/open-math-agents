import OMAReductions.R_oeis_a302985_R1

-- Credit: another contributor

/-- Witnesses exist with `x < 2`, `y < 6`, `u < 15`, `v < 10`, so the bounded statement is decided
by the kernel. -/
theorem OMA.solution : OMA.R_oeis_a302985_R1.H1 := by
  have : ∀ n < 201, 3 < n → ∃ x < 2, ∃ y < 6, ∃ u < 15, ∃ v < 10,
      2 ^ x + 3 * 2 ^ y + u ^ 2 + 2 * v ^ 2 = n := by
    decide +kernel
  intro n hn h
  obtain ⟨x, -, y, -, u, -, v, -, e⟩ := this n (by omega) h
  exact ⟨x, y, u, v, e⟩
