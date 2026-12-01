import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R2_H2_R1

-- Step Erdos1052.erdos_1052.R2.H2.R1.H3.R3.H1.R2.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R1.H3.R3.H1.R2.H2.R1
-- Credit: @azmiozgen
-- Proof: gcd(1 + n, n) = gcd(1, n) = 1.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R2_H2_R1.H1 := by
  intro p e
  rw [Nat.coprime_add_self_left]
  exact Nat.coprime_one_left _
