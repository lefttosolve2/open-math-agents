import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3_H3_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3_H3_R1_H2_R1.H2 := by
  intro n q hn ha hq hdiv
  have htwo : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have hfactor := Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) htwo
  rw [OMA.R_Erdos1052_erdos_1052_R3_H2_R2.ucnt1052_formula n hn] at hfactor
  rw [Nat.add_comm] at hdiv
  rcases hq.dvd_mul.mp (hdiv.trans hfactor) with h | h
  · exact h.trans (Nat.dvd_of_mem_primeFactors htwo)
  · exact h
