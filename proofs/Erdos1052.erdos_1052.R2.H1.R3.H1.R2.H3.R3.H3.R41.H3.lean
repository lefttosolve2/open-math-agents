import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R2_H3_R3_H3_R41

-- Step Erdos1052.erdos_1052.R2.H1.R3.H1.R2.H3.R3.H3.R41.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R2.H1.R3.H1.R2.H3.R3.H3.R41
-- Credit: @daniel0tgc
-- Graham's lemma on the largest prime factor P of a unitary perfect number n.
-- The product of 1 + p ^ e over the prime powers exactly dividing n is 2 n (lemmas of the root
-- reduction R2), so P divides one factor 1 + q ^ e. For q = 2 this is the first alternative and for
-- e >= 2 the second. If q is odd and e = 1 then P divides q + 1 <= P + 1, so P = q or P = q + 1:
-- the first gives P | 1 and the second makes two odd primes consecutive.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R2_H3_R3_H3_R41.H3 := by
  intro n P hn hP hmax
  obtain ⟨hpos, hs⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne'] at hs
  have hPp : P.Prime := Nat.prime_of_mem_primeFactors hP
  have hPn : P ∣ n := Nat.dvd_of_mem_primeFactors hP
  have hdvd : P ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    rw [hs]
    exact Dvd.dvd.mul_left hPn 2
  obtain ⟨q, hq, hPq⟩ := (Prime.dvd_finset_prod_iff hPp.prime _).mp hdvd
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  by_cases h2 : q = 2
  · left
    subst h2
    rw [Nat.factorization_def n Nat.prime_two, add_comm] at hPq
    exact hPq
  · right
    by_cases he : 2 ≤ n.factorization q
    · exact ⟨q, hq, h2, he, hPq⟩
    · exfalso
      have hpos' : 0 < n.factorization q :=
        hqp.factorization_pos_of_dvd hpos.ne' (Nat.dvd_of_mem_primeFactors hq)
      have he1 : n.factorization q = 1 := by omega
      rw [he1, pow_one] at hPq
      have hle := hmax q hq
      have h1 : P ≤ 1 + q := Nat.le_of_dvd (by omega) hPq
      have hq2 := hqp.two_le
      have hP2 := hPp.two_le
      rcases (by omega : P = q ∨ P = q + 1) with h | h
      · subst h
        have h3 : P ∣ 1 := (Nat.dvd_add_left (dvd_refl P)).mp hPq
        have := Nat.le_of_dvd one_pos h3
        omega
      · rcases hqp.eq_two_or_odd with h4 | h4
        · exact h2 h4
        · rcases hPp.eq_two_or_odd with h5 | h5 <;> omega
