import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R3

-- Step Erdos396.erdos_396.R2.H2.R3.H2.R1.H3.R3.H2
-- Credit: @heftystepon123-bit

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R3.H2 := by
  intro m p hm hp hmp
  refine Nat.factorization_eq_zero_of_not_dvd fun hd => ?_
  rw [Nat.descFactorial_eq_prod_range] at hd
  obtain ⟨i, hi, hdi⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
  rw [Finset.mem_range] at hi
  exact (Nat.le_of_dvd (by omega) hdi).not_gt (by omega)
