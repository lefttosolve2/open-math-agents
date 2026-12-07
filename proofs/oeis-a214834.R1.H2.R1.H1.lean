import OMAReductions.R_oeis_a214834_R1_H2_R1

-- Step oeis-a214834.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a214834.R1.H2.R1
-- Credit: @Whiteoak789
-- H1 := ∀ k : ℕ, 200 < k → k ≤ 350 → (0 < k → ∃ i j : ℕ, i + j + 1 = k ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime)

theorem OMA.solution : OMA.R_oeis_a214834_R1_H2_R1.H1 := by
  exact OMA.R_oeis_a214834_R1_H2_R1.H1_holds

