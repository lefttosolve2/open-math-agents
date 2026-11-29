import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R2_H2_R1

-- Step Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H2.R2.H2.R1
-- Credit: @yuka30240

open OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R2 (reverse_seed_data)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R2_H2_R1.H1 := by
  intro n hn
  rw [← Nat.factorization_def n Nat.prime_two]
  obtain ⟨htwo, hcop, hdvd⟩ := reverse_seed_data hn
  refine ⟨Nat.prime_two.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors htwo), ?_⟩
  apply (hcop.pow_right (n.factorization 2)).dvd_of_dvd_mul_left
  rwa [Nat.mul_div_cancel' (Nat.ordProj_dvd n 2)]

