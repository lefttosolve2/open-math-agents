import OMAReductions.R_oeis_a352632_R1

-- Step oeis-a352632.R1.H1: hypothesis H1 of reduction oeis-a352632.R1
-- Shorter proof: any representation of n ≤ 200 has a ≤ 14, b ≤ 9, c ≤ 3 and d ≤ 3,
-- so the kernel checks the whole bounded search at once.
-- Earlier proof: @josusanmartin (one explicit witness per n).

theorem OMA.solution : OMA.R_oeis_a352632_R1.H1 := by
  intro n h p
  obtain ⟨a, -, b, -, c, -, d, -, e⟩ := (by decide +kernel : ∀ n ≤ 200, 0 < n →
    ∃ a < 15, ∃ b < 10, ∃ c < 4, ∃ d < 4, 0 < a ∧ (a + b) * (a + 2 * b) + c ^ 4 + 2 * d ^ 4 = n) n h p
  exact ⟨a, b, c, d, e⟩
