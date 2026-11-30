import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H1_R1

private lemma key {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (p - 1) * ∑ d ∈ (p ^ k).divisors, d < p * p ^ k := by
  rw [Nat.sum_divisors_prime_pow hp]
  obtain ⟨x, rfl⟩ : ∃ x, p = x + 1 := ⟨p - 1, by have := hp.pos; omega⟩
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, pow_succ]; simp at *; nlinarith

theorem OMA.solution : OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H1_R1.H1 := by
  intro n hperf hodd hcard _
  have hσ := (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).1 hperf
  have hprod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    simpa [Finsupp.prod] using Nat.prod_factorization_pow_eq_self hperf.2.ne'
  have h3 : ∀ p ∈ n.primeFactors, p.Prime ∧ 3 ≤ p ∧ p % 2 = 1 := fun p hp => by
    obtain ⟨m, hm⟩ := Odd.of_dvd_nat hodd (Nat.dvd_of_mem_primeFactors hp)
    have := Nat.prime_of_mem_primeFactors hp
    exact ⟨this, by have := this.two_le; omega, by omega⟩
  obtain h | h | h : n.primeFactors.card = 0 ∨ n.primeFactors.card = 1 ∨ n.primeFactors.card = 2 := by
    omega
  · simp [Finset.card_eq_zero.1 h] at hprod
    simp [← hprod] at hσ
  · obtain ⟨p, h⟩ := Finset.card_eq_one.1 h
    obtain ⟨hp, hp3, -⟩ := h3 p (by simp [h])
    simp [h] at hprod
    have := key hp (n.factorization p)
    rw [hprod, hσ, ← mul_assoc] at this
    have := Nat.lt_of_mul_lt_mul_right this
    omega
  · obtain ⟨p, q, hpq, h⟩ := Finset.card_eq_two.1 h
    obtain ⟨hp, hp3, hp2⟩ := h3 p (by simp [h])
    obtain ⟨hq, hq3, hq2⟩ := h3 q (by simp [h])
    rw [h, Finset.prod_pair hpq] at hprod
    have := Nat.mul_lt_mul'' (key hp (n.factorization p)) (key hq (n.factorization q))
    rw [mul_mul_mul_comm, mul_mul_mul_comm p, hprod, ← Nat.Coprime.sum_divisors_mul
      (((Nat.coprime_primes hp hq).2 hpq).pow _ _), hprod, hσ, ← mul_assoc, mul_comm _ 2,
      ← mul_assoc] at this
    have := Nat.lt_of_mul_lt_mul_right this
    obtain h5 | h5 : 5 ≤ p ∨ 5 ≤ q := by omega
    all_goals zify [hp.one_le, hq.one_le] at *; nlinarith
