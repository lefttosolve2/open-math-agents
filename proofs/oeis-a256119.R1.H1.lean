import OMAReductions.R_oeis_a256119_R1

private def G (j : ℕ) : ℕ := ((j - 15 : ℤ) * (3 * (j - 15) - 1) / 2).toNat

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a256119_R1.H1 := by
  have : ∀ n < 301, ∃ j < 30, (n - G j = 0 ∨ ((n - G j).Prime ∧ Odd (n - G j))) ∧
      2 * (n : ℤ) = 2 * (n - G j : ℕ) + (j - 15 : ℤ) * (3 * (j - 15) - 1) := by
    decide +kernel
  intro n hn
  obtain ⟨j, -, h, e⟩ := this n (by omega)
  exact ⟨_, h, _, e⟩
