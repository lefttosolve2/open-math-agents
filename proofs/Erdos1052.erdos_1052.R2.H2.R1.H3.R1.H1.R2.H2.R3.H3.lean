import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R2_H2_R3

-- Step Erdos1052.erdos_1052.R2.H2.R1.H3.R1.H1.R2.H2.R3.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R2.H2.R1.H3.R1.H1.R2.H2.R3
-- Credit: @zangetsu787
-- H3 := ∀ n : ℕ, 0 < n → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →     (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1

/-!
Idea. Let `Q` be the set of odd prime factors of `n`. Every odd prime power `p ^ e` is odd, so
`1 + p ^ e` is even. Hence `2 ^ Q.card` divides `∏ p ∈ Q, (1 + p ^ e p)`, which divides the full
product `∏ p ∈ n.primeFactors, (1 + p ^ e p) = 2 * n`. Comparing the exponent of `2` on both sides
gives `Q.card ≤ (2 * n).factorization 2 = n.factorization 2 + 1`.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R2_H2_R3.H3 := by
  intro n hn hprod
  have hsub : n.primeFactors.erase 2 ⊆ n.primeFactors := Finset.erase_subset 2 _
  have h2dvd : 2 ^ (n.primeFactors.erase 2).card ∣
      ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := by
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    have hp' := Finset.mem_erase.mp hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp'.2
    have hodd : Odd p := hpp.odd_of_ne_two hp'.1
    have hodd' : Odd (p ^ n.factorization p) := hodd.pow
    exact even_iff_two_dvd.mp (Odd.add_odd odd_one hodd')
  have hdvd2n : 2 ^ (n.primeFactors.erase 2).card ∣ 2 * n := by
    rw [← hprod]
    exact h2dvd.trans (Finset.prod_dvd_prod_of_subset _ _ _ hsub)
  have hne : 2 * n ≠ 0 := by omega
  have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hne).mp hdvd2n
  have hfac : (2 * n).factorization 2 = n.factorization 2 + 1 := by
    rw [Nat.factorization_mul (by norm_num) hn.ne']
    simp [Nat.Prime.factorization_self Nat.prime_two, add_comm]
  omega
