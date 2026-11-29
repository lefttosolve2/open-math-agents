import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R2

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R3.H2.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R3.H2.R2
-- Credit: @stephentaylor-com
--
-- Proof. Every prime r dividing 2^a + 1 has exponent 1 in n by hypothesis, so it is an odd prime
-- factor of n with exponent 1. The odd part n / 2^a is not squarefree, so some odd prime has its
-- square dividing n, which puts it in S. The sets {primes of 2^a + 1} and S are disjoint subsets of
-- the odd prime factors of n (exponent 1 versus exponent at least 2), and each odd prime factor
-- contributes at least 1 to the 2-adic balance, whose total is a + 1.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R2.H2 := by
  intro n hn hnsq ha S hS hsimp hsum hge
  have hn0 : n ≠ 0 := hn.2.ne'
  have hfac2 : padicValNat 2 n = n.factorization 2 := (Nat.factorization_def n Nat.prime_two).symm
  have hS_mem : ∀ p ∈ S, p ∈ n.primeFactors.erase 2 ∧ 2 ≤ n.factorization p := by
    intro p hp
    obtain ⟨hpp, hp2, hpd⟩ := (hS p).mp hp
    refine ⟨Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr
      ⟨hpp, (dvd_pow_self p two_ne_zero).trans hpd, hn0⟩⟩, ?_⟩
    exact (hpp.pow_dvd_iff_le_factorization hn0).mp hpd
  have hT_mem : ∀ r ∈ (2 ^ padicValNat 2 n + 1).primeFactors,
      r ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) := by
    intro r hr
    have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hrd : r ∣ 2 ^ padicValNat 2 n + 1 := Nat.dvd_of_mem_primeFactors hr
    have he : n.factorization r = 1 := hsimp r hrp hrd
    have hr2 : r ≠ 2 := by
      rintro rfl
      have h2 : 2 ∣ 2 ^ padicValNat 2 n := dvd_pow_self 2 (by omega)
      have h1 : 2 ∣ 1 := (Nat.dvd_add_right h2).mp hrd
      omega
    have hrn : r ∈ n.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff, he]
      exact one_ne_zero
    exact Finset.mem_filter.mpr ⟨hrn, hr2, he⟩
  refine ⟨?_, hT_mem, ?_⟩
  · rw [Nat.squarefree_iff_prime_squarefree] at hnsq
    push_neg at hnsq
    obtain ⟨p, hpp, hpd⟩ := hnsq
    have hm_dvd : n / 2 ^ padicValNat 2 n ∣ n := Nat.div_dvd_of_dvd pow_padicValNat_dvd
    have hp2 : p ≠ 2 := by
      rintro rfl
      have hodd : ¬ 2 ∣ n / 2 ^ padicValNat 2 n := by
        rw [hfac2]
        exact Nat.not_dvd_ordCompl Nat.prime_two hn0
      exact hodd ((dvd_mul_right 2 2).trans hpd)
    refine ⟨p, (hS p).mpr ⟨hpp, hp2, ?_⟩⟩
    rw [sq]
    exact hpd.trans hm_dvd
  · have hTP : (2 ^ padicValNat 2 n + 1).primeFactors ⊆
        n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) := hT_mem
    have hPO : n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) ⊆
        n.primeFactors.erase 2 := by
      intro p hp
      obtain ⟨hpn, hp2, -⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_erase.mpr ⟨hp2, hpn⟩
    have hSO : S ⊆ n.primeFactors.erase 2 := fun p hp => (hS_mem p hp).1
    have hdisj : Disjoint (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)) S := by
      rw [Finset.disjoint_left]
      intro p hpP hpS
      have h1 := (Finset.mem_filter.mp hpP).2.2
      have h2 := (hS_mem p hpS).2
      omega
    have hcardO : (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1 := by
      rw [hsum]
      calc (n.primeFactors.erase 2).card = ∑ _p ∈ n.primeFactors.erase 2, 1 := by simp
        _ ≤ ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 :=
          Finset.sum_le_sum hge
    calc (2 ^ padicValNat 2 n + 1).primeFactors.card + S.card
        ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card + S.card :=
          Nat.add_le_add_right (Finset.card_le_card hTP) _
      _ = (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) ∪ S).card :=
          (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (n.primeFactors.erase 2).card := Finset.card_le_card (Finset.union_subset hPO hSO)
      _ ≤ padicValNat 2 n + 1 := hcardO
