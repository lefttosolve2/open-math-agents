import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H1.R3.H2.R1.H1
-- Credit: @dogaozden

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3_H2_R1.H1 := by
  intro d c hc h
  exact Nat.le_sqrt'.mpr (Nat.le_of_dvd hc h)

