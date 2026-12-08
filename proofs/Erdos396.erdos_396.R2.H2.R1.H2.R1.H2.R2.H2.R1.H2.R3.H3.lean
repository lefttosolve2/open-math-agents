import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R1_H2_R3

/-!
Step Erdos396.erdos_396.R2.H2.R1.H2.R1.H2.R2.H2.R1.H2.R3.H3. Since `2 ≤ M`, the least prime
factor `M.minFac` is a prime factor of `M`, so it is at most `B` by hypothesis. The product
identity is `Nat.prod_primeFactors_pow_factorization`.
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R1_H2_R3.H3 := by
  intro B M hM hB
  have hp : M.minFac.Prime := Nat.minFac_prime (by omega)
  refine ⟨⟨M.minFac, Nat.mem_primeFactors.2 ⟨hp, Nat.minFac_dvd M, by omega⟩,
    hB _ hp (Nat.minFac_dvd M)⟩, ?_⟩
  exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
