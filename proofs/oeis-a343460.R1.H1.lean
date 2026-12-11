import OMAReductions.R_oeis_a343460_R1

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a343460_R1.H1 := by
  have : ∀ n < (301:ℕ), 1 < n → ∃ k < (9:ℕ), ∃ x < (3:ℕ), ∃ y < (7:ℕ), ∃ z < (30:ℕ), 0 < k ∧
      (x : ℤ) ^ 6 + (y : ℤ) ^ 3 + (z - 15 : ℤ) * (3 * (z - 15) + 1) / 2 + 2 ^ k = n := by
    decide +kernel
  intro n hn h
  obtain ⟨k, -, x, -, y, -, z, -, e⟩ := this n (by omega) h
  exact ⟨x, y, k, _, e⟩
