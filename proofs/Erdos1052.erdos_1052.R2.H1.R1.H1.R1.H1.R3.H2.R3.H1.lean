import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R3_H2_R3

-- Step Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H1.R3.H2.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H1.R3.H2.R3
-- Credit: @diesimones
-- H1 := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →     (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R3_H2_R3.H1 := by
  intro n hn
  classical
  obtain ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne'] at hsum
  have hge1 : ∀ p ∈ n.primeFactors.erase 2, 1 ≤ (1 + p ^ n.factorization p).factorization 2 := by
    intro p hp
    obtain ⟨hp2, hpmem⟩ := Finset.mem_erase.mp hp
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hpmem
    obtain ⟨k, hk⟩ := (hpr.odd_of_ne_two hp2).pow (n := n.factorization p)
    have hdvd : 2 ∣ 1 + p ^ n.factorization p := ⟨k + 1, by omega⟩
    exact (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp hdvd
  have hprod_ne : ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => by omega
  have hcard : (n.primeFactors.erase 2).card ≤ ∑ p ∈ n.primeFactors.erase 2,
      (1 + p ^ n.factorization p).factorization 2 := by
    calc (n.primeFactors.erase 2).card = ∑ _p ∈ n.primeFactors.erase 2, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum hge1
  have hval : ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 =
      (∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)).factorization 2 := by
    rw [Nat.factorization_prod (fun _ _ => by omega), Finsupp.finsetSum_apply]
  have hdvd : ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) ∣ 2 * n := by
    rw [← hsum]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset 2 _)
  have hle := (Nat.factorization_le_iff_dvd hprod_ne (by omega)).mpr hdvd 2
  rw [Nat.factorization_mul (by omega) hpos.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_self] at hle
  omega


