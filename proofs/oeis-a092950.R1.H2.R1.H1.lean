import OMAReductions.R_oeis_a092950_R1_H2_R1

-- Step oeis-a092950.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a092950.R1.H2.R1
-- Credit: @Whiteoak789
-- H1 := ∀ n : ℕ, 300 < n → n ≤ 450 → 2 ≤ n →     ∃ j : ℕ, j ≤ 2 * (n - 1) ∧ Nat.Prime (seqVal n j)

theorem OMA.solution : OMA.R_oeis_a092950_R1_H2_R1.H1 := by
  exact OMA.R_oeis_a092950_R1_H2_R1.H1_holds

