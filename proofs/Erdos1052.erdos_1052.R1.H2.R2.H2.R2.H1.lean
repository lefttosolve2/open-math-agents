import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R2

-- Step Erdos1052.erdos_1052.R1.H2.R2.H2.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R2.H2.R2
-- Credit: @heftystepon123-bit

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R2.H1 := by
  intro n hn
  obtain ⟨hnpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod hnpos.ne'] at hsum
  have hself := OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hnpos.ne'
  have h2mem : 2 ∈ n.primeFactors := by
    by_contra h2not
    by_cases hemp : n.primeFactors = ∅
    · rw [hemp, Finset.prod_empty] at hsum
      omega
    · obtain ⟨p, hpmem⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      have hp2 : p ≠ 2 := fun h => h2not (h ▸ hpmem)
      have hpp := Nat.prime_of_mem_primeFactors hpmem
      by_cases hne : (n.primeFactors.erase p).Nonempty
      · obtain ⟨q, hq⟩ := hne
        obtain ⟨hqp_ne, hqmem⟩ := Finset.mem_erase.mp hq
        have hq2 : q ≠ 2 := fun h => h2not (h ▸ hqmem)
        have hqp := Nat.prime_of_mem_primeFactors hqmem
        have hsub : ({p, q} : Finset ℕ) ⊆ n.primeFactors := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hpmem
          · exact hqmem
        have hdvd := Finset.prod_dvd_prod_of_subset _ _ (fun r => 1 + r ^ n.factorization r) hsub
        rw [Finset.prod_pair hqp_ne.symm, hsum] at hdvd
        have h2p : 2 ∣ 1 + p ^ n.factorization p := by
          obtain ⟨k, hk⟩ := (hpp.odd_of_ne_two hp2).pow (n := n.factorization p)
          exact ⟨k + 1, by omega⟩
        have h2q : 2 ∣ 1 + q ^ n.factorization q := by
          obtain ⟨k, hk⟩ := (hqp.odd_of_ne_two hq2).pow (n := n.factorization q)
          exact ⟨k + 1, by omega⟩
        have h4 : 4 ∣ 2 * n := (show 4 = 2 * 2 by decide) ▸ (mul_dvd_mul h2p h2q).trans hdvd
        have h2n : 2 ∣ n := by obtain ⟨k, hk⟩ := h4; exact ⟨k, by omega⟩
        exact h2not (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hnpos.ne'⟩)
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        have hsing : n.primeFactors = {p} := by
          ext r
          simp only [Finset.mem_singleton]
          constructor
          · intro hr
            by_contra hrp
            have : r ∈ n.primeFactors.erase p := Finset.mem_erase.mpr ⟨hrp, hr⟩
            rw [hne] at this
            exact Finset.notMem_empty r this
          · rintro rfl
            exact hpmem
        rw [hsing, Finset.prod_singleton] at hsum hself
        have hn1 : n = 1 := by omega
        subst hn1
        simp at hpmem
  have hfact2 : n.factorization 2 = padicValNat 2 n :=
    Nat.factorization_def n Nat.prime_two
  have ha1 : 1 ≤ padicValNat 2 n := by
    rw [← hfact2]
    exact Nat.prime_two.factorization_pos_of_dvd hnpos.ne' (Nat.dvd_of_mem_primeFactors h2mem)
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
