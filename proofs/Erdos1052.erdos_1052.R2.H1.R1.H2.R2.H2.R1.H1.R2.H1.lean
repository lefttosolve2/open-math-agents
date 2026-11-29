import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H1_R2

-- Step Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H2.R1.H1.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H2.R1.H1.R2
-- Credit: @diesimones
-- H1 := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →     0 < padicValNat 2 n ∧ 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n

lemma oma_card_le (n : ℕ) (hpos : 0 < n)
    (hsum : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) :
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 := by
  classical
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

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H1_R2.H1 := by
  intro n hn
  obtain ⟨hpos, hprod⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne'] at hprod
  have hfd : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have ha : 0 < padicValNat 2 n := by
    by_contra h0
    have h0' : padicValNat 2 n = 0 := by omega
    have hcard := oma_card_le n hpos hprod
    rw [hfd, h0'] at hcard
    have h2 : 2 ∉ n.primeFactors := by
      intro hm
      have := (Nat.prime_two.dvd_iff_one_le_factorization hpos.ne').mp
        (Nat.dvd_of_mem_primeFactors hm)
      omega
    rw [Finset.erase_eq_of_notMem h2] at hcard
    obtain ⟨p, hsub⟩ := Finset.card_le_one_iff_subset_singleton.mp (by omega)
    have hn_eq := OMA.R_Erdos1052_erdos_1052_R2.prod_primeFactors_pow_self hpos.ne'
    rcases Finset.subset_singleton_iff.mp hsub with he | he
    · rw [he] at hprod
      simp at hprod
      omega
    · rw [he] at hprod hn_eq
      simp at hprod hn_eq
      have h1 : n = 1 := by omega
      rw [h1] at he
      simp at he
  refine ⟨ha, ?_⟩
  have h2mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_of_one_le_padicValNat ha, hpos.ne'⟩
  have hd : 1 + 2 ^ n.factorization 2 ∣ 2 * n :=
    hprod ▸ Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2mem
  have hsplit : 2 ^ n.factorization 2 * (n / 2 ^ n.factorization 2) = n :=
    Nat.ordProj_mul_ordCompl_eq_self n 2
  rw [hfd] at hd hsplit
  have h2a : 2 ∣ 2 ^ padicValNat 2 n := dvd_pow_self 2 (by omega)
  have hcop : Nat.Coprime (2 ^ padicValNat 2 n + 1) (2 ^ (padicValNat 2 n + 1)) := by
    apply Nat.Coprime.pow_right
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm
  have hd' : 2 ^ padicValNat 2 n + 1 ∣ 2 ^ (padicValNat 2 n + 1) * (n / 2 ^ padicValNat 2 n) := by
    have e : 2 ^ (padicValNat 2 n + 1) * (n / 2 ^ padicValNat 2 n) = 2 * n := by
      calc 2 ^ (padicValNat 2 n + 1) * (n / 2 ^ padicValNat 2 n)
          = 2 * (2 ^ padicValNat 2 n * (n / 2 ^ padicValNat 2 n)) := by ring
        _ = 2 * n := by rw [hsplit]
    rw [e, Nat.add_comm]
    exact hd
  exact hcop.dvd_of_dvd_mul_left hd'

