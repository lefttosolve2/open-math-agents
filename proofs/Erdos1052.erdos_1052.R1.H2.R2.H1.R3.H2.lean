import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R3

-- Step Erdos1052.erdos_1052.R1.H2.R2.H1.R3.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R2.H1.R3
-- Credit: @heftystepon123-bit

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R3.H2 := by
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
  have hseed_dvd_2n : 2 ^ padicValNat 2 n + 1 ∣ 2 * n := by
    rw [← hsum, add_comm, ← hfact2]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2mem
  have hseed_odd : Odd (2 ^ padicValNat 2 n + 1) := by
    obtain ⟨k, hk⟩ := dvd_pow_self 2 (by omega : padicValNat 2 n ≠ 0)
    exact ⟨k, by omega⟩
  have hseed_dvd_n : 2 ^ padicValNat 2 n + 1 ∣ n :=
    (Nat.coprime_two_right.mpr hseed_odd).dvd_of_dvd_mul_left hseed_dvd_2n
  refine ⟨?_, ?_⟩
  · intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    have hpne2 : p ≠ 2 := by
      rintro rfl
      obtain ⟨k, hk⟩ := hseed_odd
      omega
    exact Finset.mem_erase.mpr
      ⟨hpne2, Nat.mem_primeFactors.mpr ⟨hprime, hdvd.trans hseed_dvd_n, hnpos.ne'⟩⟩
  · set F := (2 ^ padicValNat 2 n + 1).primeFactors
    have hpow : 2 ^ F.card ≤ 2 ^ (padicValNat 2 n + 1) := by
      calc
        2 ^ F.card = ∏ _p ∈ F, 2 := by simp
        _ ≤ ∏ p ∈ F, p := Finset.prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
        _ ≤ 2 ^ padicValNat 2 n + 1 :=
          Nat.le_of_dvd (by positivity) (Nat.prod_primeFactors_dvd _)
        _ ≤ 2 ^ (padicValNat 2 n + 1) := by
          have : 1 ≤ 2 ^ padicValNat 2 n := Nat.one_le_two_pow
          rw [pow_succ]
          omega
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
