import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1_H2_R3

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H2.R1.H2.R3.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H2.R1.H2.R3
-- Credit: @perturbedmuffin
-- Each odd prime power p^e gives an even factor 1 + p^e, so 2^(number of odd primes) divides
-- the product over the odd primes, which divides the full product 2n; compare 2-adic valuations.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1_H2_R3.H2 := by
  intro n hn hprod
  have hsub : n.primeFactors.erase 2 ⊆ n.primeFactors := Finset.erase_subset 2 n.primeFactors
  have h1 : (2 : ℕ) ^ (n.primeFactors.erase 2).card ∣
      ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := by
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    have hp2 : p ≠ 2 := Finset.ne_of_mem_erase hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
    have hodd : Odd (p ^ n.factorization p) := (hpp.odd_of_ne_two hp2).pow
    have heven : Even (1 + p ^ n.factorization p) := by
      rw [add_comm]
      exact hodd.add_one
    exact even_iff_two_dvd.mp heven
  have h2 : (∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)) ∣ 2 * n := by
    rw [← hprod]
    exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
  have h3 : (2 : ℕ) ^ (n.primeFactors.erase 2).card ∣ 2 * n := h1.trans h2
  have h2n : 2 * n ≠ 0 := by omega
  have h4 := (Nat.prime_two.pow_dvd_iff_le_factorization h2n).mp h3
  rw [Nat.factorization_mul (by norm_num) (by omega), Finsupp.add_apply,
    Nat.Prime.factorization_self Nat.prime_two] at h4
  omega
