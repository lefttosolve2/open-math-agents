import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R3

-- Step Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H1.R3.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H1.R3
-- Credit: @huddster2000
-- H2 := ∀ n : ℕ, 0 < n → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →     (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1

-- Proof idea: every odd prime p of n contributes an even factor 1 + p ^ e, so 2 ^ (number of odd primes)
-- divides the product, which equals 2 * n, whose 2-adic valuation is n.factorization 2 + 1.

lemma OMA.two_dvd_one_add_pow_of_odd_prime (p e : ℕ) (hp : p.Prime) (h2 : p ≠ 2) :
    2 ∣ 1 + p ^ e := by
  obtain ⟨m, hm⟩ := (hp.odd_of_ne_two h2).pow (n := e)
  exact ⟨m + 1, by rw [hm]; ring⟩

lemma OMA.two_pow_card_dvd (n : ℕ) :
    2 ^ (n.primeFactors.erase 2).card ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  have h1 : 2 ^ (n.primeFactors.erase 2).card ∣
      ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := by
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    obtain ⟨hp2, hpn⟩ := Finset.mem_erase.1 hp
    exact OMA.two_dvd_one_add_pow_of_odd_prime p _ (Nat.prime_of_mem_primeFactors hpn) hp2
  exact h1.trans (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset _ _))

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R3.H2 := by
  intro n hn h
  have hd : 2 ^ (n.primeFactors.erase 2).card ∣ 2 * n := h ▸ OMA.two_pow_card_dvd n
  have hle := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).1 hd
  have h2n : (2 * n).factorization 2 = n.factorization 2 + 1 := by
    rw [Nat.factorization_mul (by norm_num) hn.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_self]
    ring
  omega
