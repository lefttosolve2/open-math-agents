import OMAReductions.R_oeis_a308950_R1_H2_R1

-- Step oeis-a308950.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a308950.R1.H2.R1
-- Credit: @Whiteoak789
-- H1 := ∀ r : ℤ, (r = 1 ∨ r = -1) → ∀ n : ℕ, 1500 < n → n ≤ 1650 → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (n : ℤ) + r = p + 2 ^ k * 3 ^ m

theorem OMA.solution : OMA.R_oeis_a308950_R1_H2_R1.H1 := by
  exact OMA.R_oeis_a308950_R1_H2_R1.H1_holds

