import OMAReductions.R_oeis_a059998_R1_H2_R1_H2_R1

-- Step oeis-a059998.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a059998.R1.H2.R1.H2.R1
-- Credit: @Whiteoak789
-- H1 := ∀ n : ℕ, 6000 < n → n ≤ 6150 → ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n

theorem OMA.solution : OMA.R_oeis_a059998_R1_H2_R1_H2_R1.H1 := by
  exact OMA.R_oeis_a059998_R1_H2_R1_H2_R1.H1_holds

