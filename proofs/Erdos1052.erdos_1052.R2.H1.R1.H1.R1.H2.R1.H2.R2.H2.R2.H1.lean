import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R2_H2_R2

-- Step Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H2.R1.H2.R2.H2.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H2.R1.H2.R2.H2.R2
-- Credit: @diesimones
-- H1 := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →     (n.factorization 2 ≤ 1 ∨ IsPrimePow (n.factorization 2)) →     Nat.gcd (ordCompl[3] (n.factorization 2)) (2 ^ n.factorization 2 + 1) ≤ 1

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

lemma oma_seed (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) :
    0 < padicValNat 2 n ∧ 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n := by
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



theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R2_H2_R2.H1 := by
  intro n hn h
  have hpos := (oma_seed n hn).1
  rw [← Nat.factorization_def n Nat.prime_two] at hpos
  rcases h with h | ⟨q, k, hq, hk, hqk⟩
  · have h1 : n.factorization 2 = 1 := by omega
    rw [h1]
    simp
  · have hq' : q.Prime := Nat.prime_iff.mpr hq
    rw [← hqk]
    by_cases hq3 : q = 3
    · subst hq3
      have : ordCompl[3] (3 ^ k) = 1 := by
        rw [Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same,
          Nat.div_self (by positivity)]
      rw [this, Nat.gcd_one_left]
    · have h3 : ¬ 3 ∣ q ^ k := fun h3 => hq3
        ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq').mp (Nat.prime_three.dvd_of_dvd_pow h3)).symm
      rw [Nat.factorization_eq_zero_of_not_dvd h3, pow_zero, Nat.div_one]
      have hF : Fact q.Prime := ⟨hq'⟩
      have hpow : ∀ j : ℕ, (2 : ZMod q) ^ (q ^ j) = 2 := by
        intro j
        induction j with
        | zero => simp
        | succ j ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]
      have hnd : ¬ q ∣ 2 ^ (q ^ k) + 1 := by
        intro hd
        have h0 : ((2 ^ (q ^ k) + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
        push_cast at h0
        rw [hpow k] at h0
        have h3' : ((3 : ℕ) : ZMod q) = 0 := by push_cast; linear_combination h0
        rw [ZMod.natCast_eq_zero_iff] at h3'
        exact hq3 ((Nat.prime_dvd_prime_iff_eq hq' Nat.prime_three).mp h3')
      have hcop : Nat.Coprime (q ^ k) (2 ^ (q ^ k) + 1) :=
        Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hq').mpr hnd)
      rw [hcop]

