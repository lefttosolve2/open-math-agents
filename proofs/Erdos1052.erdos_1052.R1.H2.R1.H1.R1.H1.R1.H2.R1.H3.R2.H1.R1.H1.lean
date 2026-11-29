import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R2_H1_R1
import Mathlib.Tactic

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3.R2.H1.R1.H1
-- Credit: @BobAlex1234
-- A power of two with exponent at most 2 is 1, 2 or 4.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R2_H1_R1.H1 := by
  intro a h
  obtain ⟨j, hj, rfl⟩ := h
  interval_cases j <;> decide
