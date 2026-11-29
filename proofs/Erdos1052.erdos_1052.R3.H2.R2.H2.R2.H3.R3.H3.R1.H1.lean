import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R3_H3_R1

-- Step Erdos1052.erdos_1052.R3.H2.R2.H2.R2.H3.R3.H3.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R3.H2.R2.H2.R2.H3.R3.H3.R1
-- Credit: @ChristFollower873461

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R3_H3_R1.H1 := by
  intro n
  constructor
  · intro hn
    exact ⟨hn.2, OMA.R_Erdos1052_erdos_1052_R3_H2_R2.ucnt1052_formula n hn⟩
  · rintro ⟨hpos, hprod⟩
    refine ⟨?_, hpos⟩
    have hsum := OMA.R_Erdos1052_erdos_1052_R3_H2_R2.ucnt1052_sum_all n hpos
    rw [OMA.R_Erdos1052_erdos_1052_R3_H2_R2.ucnt1052_sum_eq_prod n hpos, hprod] at hsum
    omega
