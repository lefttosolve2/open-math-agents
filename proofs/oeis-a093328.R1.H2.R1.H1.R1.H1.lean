import OMAReductions.R_oeis_a093328_R1_H2_R1_H1_R1

/-! Step H1: `1 ^ p = 1`, which is never `2 n ^ 2 + 3`. -/

theorem OMA.solution : OMA.R_oeis_a093328_R1_H2_R1_H1_R1.H1 := by
  intro n p _ _ _
  rw [one_pow]
  omega
