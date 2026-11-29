import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R2

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R3.H2.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R3.H2.R2
-- Credit: @heftystepon123-bit

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R2.H1 := by
  intro n hn ha4
  obtain ⟨hnpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod hnpos.ne'] at hsum
  have hfact2 : n.factorization 2 = padicValNat 2 n :=
    Nat.factorization_def n Nat.prime_two
  have h2mem : 2 ∈ n.primeFactors := by
    rw [Nat.mem_primeFactors]
    refine ⟨Nat.prime_two, ?_, hnpos.ne'⟩
    exact (dvd_pow_self 2 (by omega : padicValNat 2 n ≠ 0)).trans (hfact2 ▸ Nat.ordProj_dvd n 2)
  have h2ndvd_seed : ¬ 2 ∣ 1 + 2 ^ n.factorization 2 := by
    rw [hfact2]
    obtain ⟨k, hk⟩ := dvd_pow_self 2 (by omega : padicValNat 2 n ≠ 0)
    omega
  refine ⟨?_, ?_⟩
  · have heq :
        (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 =
          (2 * n).factorization 2 :=
      congrArg (fun x => x.factorization 2) hsum
    rw [← Finset.mul_prod_erase _ _ h2mem,
      Nat.factorization_mul (by positivity) (Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity),
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd h2ndvd_seed, zero_add,
      Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply,
      Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hnpos.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_self, hfact2] at heq
    omega
  · intro p hp
    obtain ⟨hpne2, hpmem⟩ := Finset.mem_erase.mp hp
    have hpp := Nat.prime_of_mem_primeFactors hpmem
    have h2p : 2 ∣ 1 + p ^ n.factorization p := by
      obtain ⟨k, hk⟩ := (hpp.odd_of_ne_two hpne2).pow (n := n.factorization p)
      exact ⟨k + 1, by omega⟩
    exact Nat.prime_two.factorization_pos_of_dvd (by positivity) h2p
