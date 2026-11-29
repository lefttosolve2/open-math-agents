import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R3_H2_R1

-- Step Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H1.R3.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H1.R3.H2.R1
-- Credit: @sn31122
-- H1 := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →     (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R3_H2_R1.H1 := by
  intro n hn
  obtain ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne'] at hsum
  have hpow : 2 ^ (n.primeFactors.erase 2).card ∣ ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := by
    rw [← Finset.prod_const]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp
    have hodd : Odd p := (Nat.prime_of_mem_primeFactors hmem).odd_of_ne_two hne
    exact even_iff_two_dvd.mp (by simpa using Odd.add_odd odd_one (hodd.pow))
  have hdvd : 2 ^ (n.primeFactors.erase 2).card ∣ 2 * n :=
    hpow.trans ((Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset 2 n.primeFactors)).trans (by rw [hsum]))
  have hle : (n.primeFactors.erase 2).card ≤ (2 * n).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp hdvd
  rw [Nat.factorization_mul (by norm_num) hpos.ne', Finsupp.add_apply, Nat.Prime.factorization_self Nat.prime_two] at hle
  omega

