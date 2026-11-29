import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H1_R3
import Mathlib

-- Step Erdos101.erdos_101.R1.H1.R1.H2.R1.H2.R1.H1.R3.H3: hypothesis H3 of reduction Erdos101.erdos_101.R1.H1.R1.H2.R1.H2.R1.H1.R3
-- Credit: @k-sandhu

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H1_R3.H3 := by
  intro a b hab c hc h
  have h1 : c • (b - a) = 0 := by
    rw [← add_right_inj a, add_zero]
    exact h
  rcases smul_eq_zero.mp h1 with h2 | h2
  · exact hc h2
  · exact hab (sub_eq_zero.mp h2).symm
