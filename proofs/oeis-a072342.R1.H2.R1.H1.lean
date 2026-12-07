import OMAReductions.R_oeis_a072342_R1_H2_R1

-- Step oeis-a072342.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a072342.R1.H2.R1
-- Credit: @Whiteoak789
-- H1 := ∀ n : ℕ, 3000 < n → n ≤ 3150 → ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * reverseDigits n + 1)

theorem OMA.solution : OMA.R_oeis_a072342_R1_H2_R1.H1 := by
  exact OMA.R_oeis_a072342_R1_H2_R1.H1_holds

