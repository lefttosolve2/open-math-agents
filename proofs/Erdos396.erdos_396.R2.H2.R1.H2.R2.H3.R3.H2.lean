import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R3

/-! If 9 <= m < p and p is prime, no factor of m.descFactorial 9 is divisible by p. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R3.H2 := by
  intro m p hm hp hmp
  apply Nat.factorization_eq_zero_of_not_dvd
  intro hdvd
  rw [Nat.descFactorial_eq_prod_range] at hdvd
  obtain ⟨i, hi, hpi⟩ := (hp.prime.dvd_finsetProd_iff _).mp hdvd
  rw [Finset.mem_range] at hi
  have hle : p ≤ m - i := Nat.le_of_dvd (by omega) hpi
  omega
