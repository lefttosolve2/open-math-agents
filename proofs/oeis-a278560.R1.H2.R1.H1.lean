import OMAReductions.R_oeis_a278560_R1_H2_R1

-- Step oeis-a278560.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a278560.R1.H2.R1
-- Credit: @Whiteoak789
-- H1 := ∀ n : ℕ, 300 < n → n ≤ 450 → ∃ w m : ℕ, IsTerm m ∧ n = w ^ 2 + m

theorem OMA.solution : OMA.R_oeis_a278560_R1_H2_R1.H1 := by
  exact OMA.R_oeis_a278560_R1_H2_R1.H1_holds

