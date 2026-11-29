import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R2.H1 := by
  intro n h
  have hn : n ≠ 0 := h.2.ne'
  have hform := OMA.R_Erdos1052_erdos_1052_R3_H2_R2.ucnt1052_formula n h
  have hd2 : 2 ^ (n.primeFactors.erase 2).card ∣
      ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := by
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    rw [Finset.mem_erase] at hp
    have hpp := (Nat.mem_primeFactors.1 hp.2).1
    have hodd : Odd p := hpp.odd_of_ne_two hp.1
    have hodd' : Odd (p ^ n.factorization p) := hodd.pow
    exact even_iff_two_dvd.mp (by rw [add_comm]; exact hodd'.add_one)
  have hd1 : ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) ∣ 2 * n := by
    rw [← hform]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset _ _)
  have hd3 : 2 ^ (n.primeFactors.erase 2).card ∣ 2 * n := dvd_trans hd2 hd1
  have h2n : 2 * n ≠ 0 := by omega
  have hv : (n.primeFactors.erase 2).card ≤ (2 * n).factorization 2 :=
    (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two h2n).mp hd3
  have hv2 : (2 * n).factorization 2 = n.factorization 2 + 1 := by
    rw [Nat.factorization_mul (by norm_num) hn, Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two]
    ring
  omega
