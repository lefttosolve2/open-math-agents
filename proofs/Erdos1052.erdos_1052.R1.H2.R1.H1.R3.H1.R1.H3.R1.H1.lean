import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R1_H3_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R3.H1.R1.H3.R1.H1: gcd(1 + x, x) = gcd(1, x) = 1.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R1_H3_R1.H1 :=
  fun _ _ => Nat.coprime_add_self_left.mpr (Nat.coprime_one_left _)
