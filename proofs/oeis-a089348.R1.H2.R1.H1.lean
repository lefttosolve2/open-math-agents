import OMAReductions.R_oeis_a089348_R1_H2_R1

-- Step oeis-a089348.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a089348.R1.H2.R1
-- H1 := for 3000 < n <= 3150, a n < 10 * n ^ 2 + 1
-- The finite check was already carried out in the reduction file (theorem H1_holds,
-- one explicit prime 10kn + 1 with 0 < k < n for each n); this step records it.

theorem OMA.solution : OMA.R_oeis_a089348_R1_H2_R1.H1 := by
  exact OMA.R_oeis_a089348_R1_H2_R1.H1_holds
