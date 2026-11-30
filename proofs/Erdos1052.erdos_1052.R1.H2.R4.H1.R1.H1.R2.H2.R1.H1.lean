import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R1_H1_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R1_H1_R2_H2_R1.H1 := by
  intro n q hn hq T hT
  have hpos : 0 < n := hn.2
  have hqmem : q ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqmem
  have h1 := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hdvd : q ^ T.card ∣ 2 * n := by
    rw [← h1, ← Finset.prod_const]
    refine (Finset.prod_dvd_prod_of_dvd _ _ (fun p hp => ?_)).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ (fun p hp => (hT p hp).1))
    obtain ⟨_, h1p, hd⟩ := hT p hp
    rw [h1p, pow_one]
    exact hd
  have h2n : 2 * n ≠ 0 := by omega
  rw [hqp.pow_dvd_iff_le_factorization h2n,
    Nat.factorization_mul (by norm_num : (2:ℕ) ≠ 0) hpos.ne', Finsupp.add_apply] at hdvd
  have h2 : (2:ℕ).factorization q ≤ 1 := by
    rw [Nat.prime_two.factorization, Finsupp.single_apply]
    split_ifs <;> omega
  omega
