import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H4_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H4_R2.H2 := by
  show ∀ a B : ℕ, 2 ^ a + 1 ≤ B → a ≤ Nat.log 2 B
  intro a B h
  apply Nat.le_log_of_pow_le (by norm_num)
  omega
