import OMAReductions.R_oeis_a241535_R1_H2_R1

-- Step oeis-a241535.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a241535.R1.H2.R1
-- Credit: @Whiteoak789
-- H1 := ∀ n : ℕ, 600 < n → n ≤ 750 → IsSemiprime n → Even n → 22 < n → ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ n = a + b

theorem OMA.solution : OMA.R_oeis_a241535_R1_H2_R1.H1 := by
  exact OMA.R_oeis_a241535_R1_H2_R1.H1_holds

