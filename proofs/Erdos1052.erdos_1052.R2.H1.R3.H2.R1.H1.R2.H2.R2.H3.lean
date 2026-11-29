import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R2_H2_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R2_H2_R2.H3 := by
  first
  | (intro a ha
     have hodd : Odd (2 ^ a + 1) := (Nat.even_pow.mpr ⟨even_two, by omega⟩).add_one
     refine ⟨?_, hodd⟩
     apply Nat.factorization_eq_zero_of_not_dvd
     rw [add_comm, ← even_iff_two_dvd, Nat.not_even_iff_odd]
     exact hodd)
  | (intro a ha
     have h2 : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
     refine ⟨Nat.factorization_eq_zero_of_not_dvd (by omega), ?_⟩
     rw [Nat.odd_iff]
     omega)
