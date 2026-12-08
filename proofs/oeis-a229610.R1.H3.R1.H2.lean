import OMAReductions.R_oeis_a229610_R1_H3_R1

-- Step oeis-a229610.R1.H3.R1.H2
-- Credit: @shingokmg
-- Method: Real.add_one_le_exp.

theorem OMA.solution : OMA.R_oeis_a229610_R1_H3_R1.H2 := by
  intro u _
  linarith [Real.add_one_le_exp u]
