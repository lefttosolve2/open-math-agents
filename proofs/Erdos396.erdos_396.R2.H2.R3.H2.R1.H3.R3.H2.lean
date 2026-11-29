import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R3

-- Step Erdos396.erdos_396.R2.H2.R3.H2.R1.H3.R3.H2
-- Credit: @filandra

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R3.H2 := by
  intro m p hm9 hp hmp
  rw [Nat.descFactorial_eq_prod_range]
  apply Nat.factorization_eq_zero_of_not_dvd
  intro hd
  rw [hp.prime.dvd_finsetProd_iff] at hd
  obtain ⟨i, hi, hpi⟩ := hd
  rw [Finset.mem_range] at hi
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hpi

