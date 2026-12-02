import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H1_R3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H1_R3.H1 := by
  intro n hn
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hd : 2 ^ padicValNat 2 n ∣ n := pow_padicValNat_dvd
  exact ⟨hd, Nat.le_of_dvd hn hd⟩
