import OMAReductions.R_oeis_a100949_R1_H2_R1

/-!
For each integer from 51 through 150 the reduction certifies a sum of a
prime and a semiprime, which gives a positive count of representations.
-/

theorem OMA.solution : OMA.R_oeis_a100949_R1_H2_R1.H1 := by
  exact OMA.R_oeis_a100949_R1_H2_R1.H1_holds
