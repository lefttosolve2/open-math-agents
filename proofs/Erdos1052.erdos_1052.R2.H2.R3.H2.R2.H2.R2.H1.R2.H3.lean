import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R2_H1_R2

-- Step Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H2.R2.H1.R2.H3
-- Credit: @bensilone
-- Unitary divisor sum = product formula, via the lemmas of reduction Erdos1052.erdos_1052.R2.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R2_H1_R2.H3 :=
  fun _ h => ⟨h.2, (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod h.2.ne').symm.trans (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect h).2⟩
