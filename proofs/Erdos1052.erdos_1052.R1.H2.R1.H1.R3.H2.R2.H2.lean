import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R2

/-! Nonemptiness of S, embedding of seed primes into simple primes P, and disjoint prime count bound. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R2.H2 := by
  intro n hn hnsq ha1 S hS hsimp hsum2 hge1
  have hpos : 0 < n := hn.2
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2a_dvd : 2 ^ padicValNat 2 n ∣ n := by
    rw [← ha]; exact Nat.ordProj_dvd n 2
  set m := n / 2 ^ padicValNat 2 n with hm_def
  have hmul : 2 ^ padicValNat 2 n * m = n := Nat.mul_div_cancel' h2a_dvd
  have hm0 : m ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hmul; omega
  have h2ndvd_m : ¬ 2 ∣ m := by
    intro h2m
    have hfac := congrArg (fun x => x.factorization 2) hmul.symm
    rw [Nat.factorization_mul (by positivity) hm0, Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Finsupp.single_eq_same] at hfac
    have hpos_m := Nat.prime_two.factorization_pos_of_dvd hm0 h2m
    omega
  have hSne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hnsq
    intro x hx
    by_contra hnu
    have hx0 : x ≠ 0 := by
      rintro rfl; rw [zero_mul] at hx; exact hm0 (zero_dvd_iff.mp hx)
    have hx1 : x ≠ 1 := fun h1 => hnu (h1 ▸ isUnit_one)
    obtain ⟨p, hpr, hpx⟩ := Nat.exists_prime_and_dvd hx1
    have hp2m : p ^ 2 ∣ m := by
      rw [sq]
      exact (mul_dvd_mul hpx hpx).trans hx
    have hpm : p ∣ m := (dvd_pow_self p (by decide)).trans hp2m
    have hp2 : p ≠ 2 := fun h2 => h2ndvd_m (h2 ▸ hpm)
    have hp2n : p ^ 2 ∣ n := hp2m.trans (Nat.div_dvd_of_dvd h2a_dvd)
    have hpS : p ∈ S := (hS p).mpr ⟨hpr, hp2, hp2n⟩
    rw [hemp] at hpS
    exact Finset.notMem_empty p hpS
  set A := (2 ^ padicValNat 2 n + 1).primeFactors
  set P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  have hsubP : A ⊆ P := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hpdvd := Nat.dvd_of_mem_primeFactors hp
    have hp2 : p ≠ 2 := by
      rintro rfl
      have h2p : 2 ∣ 2 ^ padicValNat 2 n := dvd_pow_self 2 (by omega)
      have h1 : 2 ∣ 1 := (Nat.dvd_add_right h2p).mp hpdvd
      norm_num at h1
    have hfac1 : n.factorization p = 1 := hsimp p hpr hpdvd
    have hpn : p ∣ n := Nat.dvd_of_factorization_pos (by omega)
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr, hpn, hpos.ne'⟩, hp2, hfac1⟩
  have hAsub : A ⊆ n.primeFactors.erase 2 := by
    intro p hp
    have hpP := Finset.mem_filter.mp (hsubP hp)
    exact Finset.mem_erase.mpr ⟨hpP.2.1, hpP.1⟩
  have hSsub : S ⊆ n.primeFactors.erase 2 := by
    intro p hp
    obtain ⟨hpr, hp2, hp2n⟩ := (hS p).mp hp
    have hpn : p ∣ n := (dvd_pow_self p (by decide)).trans hp2n
    exact Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hpr, hpn, hpos.ne'⟩⟩
  have hdisj : Disjoint A S := by
    rw [Finset.disjoint_left]
    intro p hpA hpS
    have hfac1 : n.factorization p = 1 := (Finset.mem_filter.mp (hsubP hpA)).2.2
    obtain ⟨hpr, _, hp2n⟩ := (hS p).mp hpS
    have h2le : 2 ≤ n.factorization p := (hpr.pow_dvd_iff_le_factorization hpos.ne').mp hp2n
    omega
  have hcard : A.card + S.card ≤ padicValNat 2 n + 1 := by
    calc A.card + S.card
        = (A ∪ S).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (n.primeFactors.erase 2).card := Finset.card_le_card (Finset.union_subset hAsub hSsub)
      _ = ∑ _p ∈ n.primeFactors.erase 2, 1 := Finset.card_eq_sum_ones _
      _ ≤ ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 :=
          Finset.sum_le_sum fun p hp => hge1 p hp
      _ = padicValNat 2 n + 1 := hsum2.symm
  exact ⟨hSne, hsubP, hcard⟩
