import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R1_H2_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R1_H2_R3.H3 := by
  intro B M hM hB
  have hM1 : M ≠ 1 := by omega
  have hM0 : M ≠ 0 := by omega
  refine ⟨⟨M.minFac, ?_, ?_⟩, ?_⟩
  · exact Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hM1, Nat.minFac_dvd M, hM0⟩
  · exact hB _ (Nat.minFac_prime hM1) (Nat.minFac_dvd M)
  · have h := Nat.factorization_prod_pow_eq_self hM0
    rw [Finsupp.prod, Nat.support_factorization] at h
    exact h
