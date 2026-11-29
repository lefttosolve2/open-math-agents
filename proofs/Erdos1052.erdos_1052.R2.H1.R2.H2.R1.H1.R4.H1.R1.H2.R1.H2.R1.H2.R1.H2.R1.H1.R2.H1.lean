import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2.H1 := by
  intro n hn q hq
  obtain ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne'] at hsum
  have hd : q ∣ 2 * n := dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hq) 2
  rw [← hsum] at hd
  obtain ⟨r, hr, hdiv⟩ := ((Nat.prime_of_mem_primeFactors hq).prime.dvd_finsetProd_iff _).mp hd
  exact ⟨r, hr, by simpa only [Nat.add_comm] using hdiv⟩
