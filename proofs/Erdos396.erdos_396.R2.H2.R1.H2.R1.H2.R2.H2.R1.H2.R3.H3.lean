import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R1_H2_R3

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R1_H2_R3.H3 := by
  intro B M hM hsm
  have hM1 : M ≠ 1 := by omega
  have hM0 : M ≠ 0 := by omega
  have hmin_p : M.minFac.Prime := Nat.minFac_prime hM1
  have hmin_d : M.minFac ∣ M := Nat.minFac_dvd M
  have hmin_mem : M.minFac ∈ M.primeFactors := Nat.mem_primeFactors.mpr ⟨hmin_p, hmin_d, hM0⟩
  refine ⟨⟨M.minFac, hmin_mem, hsm M.minFac hmin_p hmin_d⟩, ?_⟩
  simpa [Finsupp.prod, Nat.support_factorization] using Nat.factorization_prod_pow_eq_self hM0
