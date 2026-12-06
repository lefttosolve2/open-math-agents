import OMAReductions.R_oeis_a093328_R1_H2_R1_H1_R1

-- Step oeis-a093328.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a093328.R1.H2.R1.H1.R1
-- Credit: @Whiteoak789
-- H1 := ∀ n p : ℕ, p.Prime → 5 ≤ p → p % 4 = 1 → (1 : ℕ) ^ p ≠ 2 * n ^ 2 + 3

theorem OMA.solution : OMA.R_oeis_a093328_R1_H2_R1_H1_R1.H1 := by
  intro n p _ _ _
  rw [one_pow]
  omega

