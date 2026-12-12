import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R1_H2_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R1_H2_R2.H3 := by
  intro a ha
  have hodd : Odd (2 ^ a + 1) := Even.add_one ((Nat.even_pow.2 ⟨even_two, by omega⟩))
  refine ⟨?_, hodd⟩
  apply Nat.factorization_eq_zero_of_not_dvd
  rw [add_comm]
  exact fun h => (Nat.not_even_iff_odd.2 hodd) (even_iff_two_dvd.2 h)
