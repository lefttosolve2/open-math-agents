import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R3.H3 := by
  intro n hn hprod
  have hne : ∀ p ∈ n.primeFactors, 1 + p ^ n.factorization p ≠ 0 := fun p _ => by positivity
  have h2n : (2 * n).factorization 2 = n.factorization 2 + 1 := by
    rw [Nat.factorization_mul (by norm_num) (by omega), Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two]
    omega
  have hsum := congrArg (fun m => m.factorization 2) hprod
  simp only at hsum
  rw [Nat.factorization_prod hne, Finsupp.finset_sum_apply, h2n] at hsum
  rw [← hsum]
  calc (n.primeFactors.erase 2).card = ∑ p ∈ n.primeFactors.erase 2, 1 := by simp
    _ ≤ ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 := by
        apply Finset.sum_le_sum
        intro p hp
        have hpF := Finset.mem_of_mem_erase hp
        have hp2 := Finset.ne_of_mem_erase hp
        have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpF
        have hodd : p % 2 = 1 := Nat.odd_iff.mp (hpp.odd_of_ne_two hp2)
        have hpow : p ^ n.factorization p % 2 = 1 := by
          rw [Nat.pow_mod, hodd]
          norm_num
        have hdvd : 2 ^ 1 ∣ 1 + p ^ n.factorization p := by
          rw [pow_one]
          omega
        exact (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp hdvd
    _ ≤ ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 :=
        Finset.sum_le_sum_of_subset (Finset.erase_subset 2 _)
