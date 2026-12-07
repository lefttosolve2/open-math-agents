import OMAReductions.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R3

-- Step AlmostPerfectNumbers.exists_almost_perfect_not_power_of_two.R1.H1.R3.H1: hypothesis H1 of reduction AlmostPerfectNumbers.exists_almost_perfect_not_power_of_two.R1.H1.R3
-- Credit: @Whiteoak789
-- H1 := ∀ a p e : ℕ, 1 ≤ a → p.Prime → Odd (p ^ e) → 1 ≤ e →     ¬ (1 + (2 ^ (a + 1) - 1) * σ 1 (p ^ e) = 2 * (2 ^ a * p ^ e))

theorem OMA.solution : OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R3.H1 := by
  exact OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R3.h1_proved

