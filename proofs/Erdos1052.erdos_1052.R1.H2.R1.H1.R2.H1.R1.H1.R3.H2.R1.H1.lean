import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H1_R3_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H1_R3_H2_R1.H1 := by
  intro n hn _
  have hn0 : n ≠ 0 := hn.2.ne'
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hF : ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 = n.factorization 2 + 1 := by
    have h := congrArg (·.factorization 2) hprod
    rw [Nat.factorization_prod fun _ _ => by omega, Finsupp.finsetSum_apply,
      Nat.factorization_mul two_ne_zero hn0, Finsupp.add_apply, Nat.prime_two.factorization_self] at h
    omega
  have h1f {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : 1 ≤ (1 + p ^ a).factorization 2 := by
    obtain ⟨k, hk⟩ := (hp.odd_of_ne_two hp2).pow (n := a)
    exact (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).1 ⟨k + 1, by omega⟩
  have h2mem : 2 ∈ n.primeFactors := by
    by_contra h2
    have hcard : n.primeFactors.card ≤ 1 := by
      have hk : n.factorization 2 = 0 := Finsupp.notMem_support_iff.1 (by simpa using h2)
      calc n.primeFactors.card = ∑ _ ∈ n.primeFactors, 1 := by simp
        _ ≤ ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 :=
          Finset.sum_le_sum fun p hp => h1f (Nat.prime_of_mem_primeFactors hp) fun e => h2 (e ▸ hp)
        _ = 1 := by omega
    have hself := OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hn0
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hcard with h0 | h1
    · rw [Finset.card_eq_zero.1 h0] at hprod hself; simp at hprod hself; omega
    · obtain ⟨p, hp⟩ := Finset.card_eq_one.1 h1
      have hpp : p ∈ n.primeFactors := by simp [hp]
      rw [hp] at hprod hself; simp at hprod hself
      have := (Nat.prime_of_mem_primeFactors hpp).two_le
      have := Nat.le_of_dvd hn.2 (Nat.dvd_of_mem_primeFactors hpp)
      omega
  have hk : 1 ≤ n.factorization 2 := (Nat.prime_two.dvd_iff_one_le_factorization hn0).1 (Nat.dvd_of_mem_primeFactors h2mem)
  have hsumO : ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 = n.factorization 2 + 1 := by
    rw [← Finset.add_sum_erase _ _ h2mem] at hF
    have : (1 + 2 ^ n.factorization 2).factorization 2 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd <| by have := dvd_pow_self 2 (by omega : n.factorization 2 ≠ 0); omega
    omega
  refine ⟨hk, by rw [← Nat.factorization_def n Nat.prime_two]; omega, hsumO, ?_⟩
  rw [Finset.card_filter, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib, ← hsumO]
  refine Finset.sum_le_sum fun p hp => ?_
  split_ifs with hc
  · obtain ⟨k, hk⟩ := hc.2
    have : p ^ n.factorization p % 4 = 3 := by
      rw [hk, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, Nat.pow_mod p 2, hc.1]; norm_num
    exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).1 (by omega : 2 ^ 2 ∣ 1 + p ^ n.factorization p)
  · exact h1f (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)) (Finset.ne_of_mem_erase hp)
