import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R2_H1_R1

-- Credit: @quenzburn
-- Proof adapted from the merged proof of Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H1.R3.H2.R1.H2 (credit there: @PieLord757, PR #66267); same statement.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R2_H1_R1.H2 := by
  intro n hn
  exact Nat.prod_factorization_pow_eq_self hn.ne'
