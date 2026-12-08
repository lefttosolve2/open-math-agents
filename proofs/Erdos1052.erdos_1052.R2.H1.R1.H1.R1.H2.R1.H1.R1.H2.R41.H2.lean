import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R41

/-!
Step Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H2.R1.H1.R1.H2.R41.H2. The product formula of the reduction
`R2` (`sum_udiv_of_isUnitaryPerfect` and `sum_udiv_eq_prod`) gives
`∏ q ∈ n.primeFactors, (1 + q ^ v_q(n)) = 2 n`, so `p + 1 = 1 + p ^ 1` divides `2 n`. An odd prime
`r` dividing `p + 1` divides `n`, so `p ≤ r ≤ p + 1` by the minimality of `p`. Here `r = p` gives
`p ∣ 1`, and `r = p + 1` is even since `p` is odd. So `2` is the only prime factor of `p + 1`,
which is then a power of `2` by `Nat.eq_prime_pow_of_unique_prime_dvd`.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R41.H2 := by
  intro n p hn hp hp2 hmin hfac
  obtain ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne'] at hsum
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hdvd : p + 1 ∣ 2 * n := by
    have h : 1 + p ^ n.factorization p ∣ ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) :=
      Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp
    rw [hfac, pow_one, hsum, Nat.add_comm] at h
    exact h
  have key : ∀ r : ℕ, r.Prime → r ∣ p + 1 → r = 2 := by
    intro r hr hrd
    by_contra hr2
    have hrn : r ∣ n := by
      rcases (Nat.Prime.dvd_mul hr).1 (hrd.trans hdvd) with h | h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 h) hr2
      · exact h
    have hpr : p ≤ r := hmin r (Nat.mem_primeFactors.2 ⟨hr, hrn, hpos.ne'⟩) hr2
    have hrle : r ≤ p + 1 := Nat.le_of_dvd (by omega) hrd
    have hpodd : Odd p := hpp.odd_of_ne_two hp2
    have hrodd : Odd r := hr.odd_of_ne_two hr2
    rcases Nat.eq_or_lt_of_le hpr with h | h
    · rw [← h] at hrd
      have h1 : p ∣ 1 := (Nat.dvd_add_right (dvd_refl p)).1 hrd
      exact hpp.one_lt.ne' (Nat.dvd_one.1 h1)
    · have hr' : r = p + 1 := by omega
      rw [hr'] at hrodd
      obtain ⟨k, hk⟩ := hpodd
      obtain ⟨m, hm⟩ := hrodd
      omega
  exact ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (by omega) (fun hr hrd => key _ hr hrd)⟩
