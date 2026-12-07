import OMAReductions.R_oeis_a254041_R1_H2_R1

-- Step oeis-a254041.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a254041.R1.H2.R1
-- Credit: @Whiteoak789
-- H1 := ∀ n : ℕ, 300 < n → n ≤ 450 → 4 < n →     ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * n

theorem OMA.solution : OMA.R_oeis_a254041_R1_H2_R1.H1 := by
  exact OMA.R_oeis_a254041_R1_H2_R1.H1_holds

