import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R1_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R4.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R4.H2.R1.H2.R1
-- Credit: @diesimones
-- H1 := 

lemma oma_seed (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) :
    0 < padicValNat 2 n ∧ 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n := by
  have hpos : 0 < n := hn.2
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hfd : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have ha : 0 < padicValNat 2 n := by
    by_contra h0
    have h0' : padicValNat 2 n = 0 := by omega
    have hcard := OMA.R_Erdos1052_erdos_1052_R1.card_odd_primeFactors_le hn
    rw [h0'] at hcard
    have h2 : 2 ∉ n.primeFactors := by
      intro hm
      have := (Nat.prime_two.dvd_iff_one_le_factorization hpos.ne').mp
        (Nat.dvd_of_mem_primeFactors hm)
      omega
    have hfilt : n.primeFactors.filter (fun p => p ≠ 2) = n.primeFactors :=
      Finset.filter_true_of_mem (fun p hp h => h2 (h ▸ hp))
    rw [hfilt] at hcard
    obtain ⟨p, hsub⟩ := Finset.card_le_one_iff_subset_singleton.mp (by omega)
    have hn_eq := OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hpos.ne'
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

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R1_H2_R1.H1 := by
  intro n hn
  obtain ⟨ha, hd⟩ := oma_seed n hn
  have hpos : 0 < n := hn.2
  have hm0 : n / 2 ^ padicValNat 2 n ≠ 0 := by
    have := Nat.ordProj_mul_ordCompl_eq_self n 2
    rw [Nat.factorization_def n Nat.prime_two] at this
    intro h
    rw [h, mul_zero] at this
    omega
  have h1 := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hd
  have h2 := Nat.lt_two_pow_self (n := padicValNat 2 n)
  omega

