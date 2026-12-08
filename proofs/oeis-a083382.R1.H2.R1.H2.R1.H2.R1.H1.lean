import OMAReductions.R_oeis_a083382_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a083382.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a083382.R1.H2.R1.H2.R1.H2.R1
-- Credit: @amsator
-- H1 := ∀ m : ℕ, 60 ≤ m → m ≤ 209 → ∃ p : ℕ, p.Prime ∧ m * m < p ∧ p < m * (m + 1)

theorem OMA.solution : OMA.R_oeis_a083382_R1_H2_R1_H2_R1_H2_R1.H1 :=
  OMA.R_oeis_a083382_R1_H2_R1_H2_R1_H2_R1.H1_holds
