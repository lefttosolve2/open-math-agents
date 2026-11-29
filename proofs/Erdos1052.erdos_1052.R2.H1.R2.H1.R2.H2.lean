import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R2

-- Problem: Erdos1052.erdos_1052.R2.H1.R2.H1.R2.H2
-- Credit: @mijuny

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R2.H2 := by
  intro n _hn
  dsimp only
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  intro hS4 he2 hbal
  refine ⟨?_, ?_, ?_⟩
  · rw [hbal, ← Finset.prod_pow]
    have hdivR : (∏ q ∈ R, q ^ 2) ∣ (∏ q ∈ R, q ^ n.factorization q) :=
      Finset.prod_dvd_prod_of_dvd _ _ fun q hq => pow_dvd_pow q (he2 q hq)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdivR _) _
  · intro q hq
    have hq2_dvd_rhs : q ^ 2 ∣
        2 ^ (n.factorization 2 + 1) * (∏ r ∈ R, r ^ n.factorization r) * (∏ p ∈ S, p) := by
      have h1 : q ^ 2 ∣ q ^ n.factorization q := pow_dvd_pow q (he2 q hq)
      have h2 : q ^ n.factorization q ∣ ∏ r ∈ R, r ^ n.factorization r :=
        Finset.dvd_prod_of_mem (fun r => r ^ n.factorization r) hq
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h1.trans h2) _) _
    rw [← hbal] at hq2_dvd_rhs
    have hsplit : (1 + 2 ^ n.factorization 2) * (∏ r ∈ R, (1 + r ^ n.factorization r)) * (∏ p ∈ S, (1 + p)) =
        (1 + q ^ n.factorization q) *
        ((1 + 2 ^ n.factorization 2) * (∏ r ∈ R.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ S, (1 + p))) := by
      rw [← Finset.mul_prod_erase R (fun r => 1 + r ^ n.factorization r) hq]
      ring
    rw [hsplit] at hq2_dvd_rhs
    have hcop : Nat.Coprime (q ^ 2) (1 + q ^ n.factorization q) := by
      have hcop1 : Nat.Coprime (q ^ n.factorization q) (1 + q ^ n.factorization q) := by
        rw [add_comm, Nat.coprime_self_add_right]
        exact Nat.coprime_one_right _
      exact hcop1.coprime_dvd_left (pow_dvd_pow q (he2 q hq))
    exact hcop.dvd_of_dvd_mul_left hq2_dvd_rhs
  · intro p hpS
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    set pmax := S.max' hSne
    have hpmaxS : pmax ∈ S := Finset.max'_mem S hSne
    have hp_le_max : p ≤ pmax := Finset.le_max' S p hpS
    have hpmax_prime : pmax.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hpmaxS).1
    have hpmax_ne2 : pmax ≠ 2 := (Finset.mem_filter.mp hpmaxS).2.1
    have hpmax_odd : Odd pmax := hpmax_prime.odd_of_ne_two hpmax_ne2
    set M := (1 + 2 ^ n.factorization 2) * (∏ q ∈ R, (1 + q ^ n.factorization q))
    have hdvd_rhs : pmax ∣
        2 ^ (n.factorization 2 + 1) * (∏ q ∈ R, q ^ n.factorization q) * (∏ q ∈ S, q) :=
      dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id hpmaxS) _
    rw [← hbal] at hdvd_rhs
    have hdvdM : pmax ∣ M := by
      rcases hpmax_prime.dvd_mul.mp hdvd_rhs with hM | hSprod
      · exact hM
      · exfalso
        obtain ⟨t, htS, hpt⟩ := (hpmax_prime.prime.dvd_finsetProd_iff (fun q => 1 + q)).mp hSprod
        have ht_prime : t.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp htS).1
        have ht_ne2 : t ≠ 2 := (Finset.mem_filter.mp htS).2.1
        have ht_odd : Odd t := ht_prime.odd_of_ne_two ht_ne2
        have ht_le : t ≤ pmax := Finset.le_max' S t htS
        obtain ⟨k, hk⟩ := hpt
        have hp_ge2 : 2 ≤ pmax := hpmax_prime.two_le
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · omega
        · by_cases hk1 : k = 1
          · subst hk1
            obtain ⟨m, hm⟩ := hpmax_odd
            obtain ⟨r, hr⟩ := ht_odd
            omega
          · have hk2 : 2 ≤ k := by omega
            nlinarith
    have hMpos : 0 < M :=
      Nat.mul_pos (by positivity) (Finset.prod_pos fun _ _ => by positivity)
    exact hp_le_max.trans (Nat.le_of_dvd hMpos hdvdM)
