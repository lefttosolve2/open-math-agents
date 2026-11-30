import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H2_R1_H2_R1

-- Step Erdos396.erdos_396.R2.H2.R1.H2.R2.H3.R2.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R1.H2.R2.H3.R2.H2.R1.H2.R1
-- Credit: @DataCraftsmanAU
-- Dividing twice by p is dividing by p * p.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H2_R1_H2_R1.H1 := by
  intro n p
  rw [Nat.div_div_eq_div_mul, pow_two]
