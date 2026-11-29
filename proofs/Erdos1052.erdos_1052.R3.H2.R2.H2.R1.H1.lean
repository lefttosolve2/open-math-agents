import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1

-- Step Erdos1052.erdos_1052.R3.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R3.H2.R2.H2.R1
-- Credit: @pawvazelk-arch

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1.H1 := by
  intro n hn
  exact ⟨hn.2, OMA.R_Erdos1052_erdos_1052_R3_H2_R2.ucnt1052_formula n hn⟩
