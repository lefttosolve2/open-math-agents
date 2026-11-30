import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R1_H2_R3

-- Step Erdos396.erdos_396.R2.H2.R1.H2.R1.H2.R1.H2.R3.H1
-- Credit: @brandgoett2001

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R1_H2_R3.H1 := by
  unfold OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R1_H2_R3.H1
  intro n p j _
  exact Nat.mul_div_le_mul_div_assoc 2 n (p ^ j)
