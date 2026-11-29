import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H2_R3_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H2_R3_H2_R1.H3 := by
  intro n hn hform
  have hd2 : 2 ^ (n.primeFactors.erase 2).card ∣
      ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := by
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    rw [Finset.mem_erase] at hp
    have hpp := (Nat.mem_primeFactors.1 hp.2).1
    have hodd' : Odd (p ^ n.factorization p) := (hpp.odd_of_ne_two hp.1).pow
    exact even_iff_two_dvd.mp (by rw [add_comm]; exact hodd'.add_one)
  have hd1 : ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) ∣ 2 * n := by
    rw [← hform]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset _ _)
  have hv : (n.primeFactors.erase 2).card ≤ (2 * n).factorization 2 :=
    (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp (dvd_trans hd2 hd1)
  have hv2 : (2 * n).factorization 2 = n.factorization 2 + 1 := by
    rw [Nat.factorization_mul (by norm_num) (by omega), Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two]
    ring
  omega
