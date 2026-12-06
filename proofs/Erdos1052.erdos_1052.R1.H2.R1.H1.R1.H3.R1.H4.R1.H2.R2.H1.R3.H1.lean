import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R2_H1_R3

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H2.R2.H1.R3.H1:
-- the 2-power part of a positive n divides n, hence is at most n.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R2_H1_R3.H1 :=
  fun _ hn => ⟨pow_padicValNat_dvd, Nat.le_of_dvd hn pow_padicValNat_dvd⟩
