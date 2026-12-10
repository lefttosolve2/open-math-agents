import OMAReductions.R_oeis_a182750_R1

-- Reduction oeis-a182750.R1.H3.R1 of step oeis-a182750.R1.H3
-- Credit: @para1lel

namespace OMA.R_oeis_a182750_R1_H3_R1

open OMA.R_oeis_a182750_R1 (len_digits)

private theorem card_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (p ^ e).divisors.card = e + 1 := by
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]

private theorem card_split {p m : ℕ} (hp : p.Prime) (hm : m ≠ 0) :
    m.divisors.card = (m.factorization p + 1) * (m / p ^ m.factorization p).divisors.card := by
  conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self m p]
  rw [Nat.Coprime.card_divisors_mul ((Nat.coprime_ordCompl hp hm).pow_left _), card_prime_pow hp]

private theorem of_card_one {m : ℕ} (hm : m ≠ 0) (h : m.divisors.card = 1) : m = 1 := by
  by_contra hne
  have hs : ({m, 1} : Finset ℕ) ⊆ m.divisors := by
    simp [Finset.insert_subset_iff, Nat.mem_divisors_self _ hm, Nat.one_mem_divisors.mpr hm]
  have hle := Finset.card_le_card hs
  rw [Finset.card_pair hne, h] at hle
  omega

private theorem pow_of_prime_card {m p : ℕ} (hm : m ≠ 0) (hp : p.Prime)
    (hc : m.divisors.card = p) : ∃ q : ℕ, q.Prime ∧ m = q ^ (p - 1) := by
  have hm1 : m ≠ 1 := by
    rintro rfl
    exact hp.ne_one (by simpa [Nat.divisors_one] using hc.symm)
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hm1
  have hv := hq.factorization_pos_of_dvd hm hqd
  have he := (card_split hq hm).symm.trans hc
  rcases (Nat.dvd_prime hp).mp (Dvd.intro _ he) with h | h
  · omega
  have ht : (m / q ^ m.factorization q).divisors.card = 1 := by
    rw [h] at he
    exact Nat.eq_of_mul_eq_mul_left hp.pos (he.trans (Nat.mul_one p).symm)
  have ht1 := of_card_one (Nat.ordCompl_pos q hm).ne' ht
  have hm' := (Nat.ordProj_mul_ordCompl_eq_self m q).symm
  change m = q ^ m.factorization q * (m / q ^ m.factorization q) at hm'
  exact ⟨q, hq, by rw [hm', ht1, mul_one, show m.factorization q = p - 1 by omega]⟩

private theorem power_misses_digits {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    (Nat.digits 10 (p ^ (p ^ 2 - 1))).length ≠ p ^ 2 := by
  intro hd
  have hlow := (Nat.lt_digits_length_iff (b := 10) (k := p ^ 2 - 1) (by decide)
    (p ^ (p ^ 2 - 1))).mp (by rw [hd]; exact Nat.sub_lt (pow_pos hp.pos _) (by decide))
  have hhigh := (Nat.digits_length_le_iff (b := 10) (k := p ^ 2) (by decide)
    (p ^ (p ^ 2 - 1))).mp hd.le
  by_cases h11 : 11 ≤ p
  · have hn : 121 ≤ p ^ 2 := by
      change (11 : ℕ) ^ 2 ≤ p ^ 2
      exact Nat.pow_le_pow_left h11 2
    have hs : 10 ^ (121 : ℕ) ≤ p ^ (120 : ℕ) :=
      (show (10 : ℕ) ^ 121 ≤ 11 ^ 120 by decide +kernel).trans (Nat.pow_le_pow_left h11 120)
    have ht : 10 ^ (p ^ 2 - 121) ≤ p ^ (p ^ 2 - 121) := Nat.pow_le_pow_left (by omega) _
    have hb := Nat.mul_le_mul hs ht
    rw [← pow_add, ← pow_add, show 121 + (p ^ 2 - 121) = p ^ 2 by omega,
      show 120 + (p ^ 2 - 121) = p ^ 2 - 1 by omega] at hb
    exact (not_lt_of_ge hb) hhigh
  · interval_cases p
    all_goals first | (norm_num at hp; done) | norm_num at hlow

private def PrimeInterval (p : ℕ) : Prop :=
  ∃ q : ℕ, q.Prime ∧ q ≠ p ∧ 10 ^ (p ^ 2 - 1) ≤ (p * q) ^ (p - 1) ∧
    (p * q) ^ (p - 1) < 10 ^ (p ^ 2)

private theorem prime_square_iff {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    PrimeInterval p ↔ ∃ m : ℕ, p ^ 2 ∣ m ∧ (Nat.digits 10 m).length = p ^ 2 ∧
      m.divisors.card = p ^ 2 := by
  constructor
  · rintro ⟨q, hq, hne, hlo, hhi⟩
    refine ⟨(p * q) ^ (p - 1), ?_, len_digits (by positivity) hlo hhi, ?_⟩
    · rw [mul_pow]
      exact dvd_mul_of_dvd_left (pow_dvd_pow p (by omega)) _
    · rw [mul_pow, Nat.Coprime.card_divisors_mul
        (((Nat.coprime_primes hp hq).mpr hne.symm).pow (p - 1) (p - 1)),
        card_prime_pow hp, card_prime_pow hq, Nat.sub_add_cancel hp.one_lt.le, pow_two]
  · rintro ⟨m, hmd, hlen, hc⟩
    have hm : m ≠ 0 := by
      rintro rfl
      exact (pow_ne_zero 2 hp.ne_zero) (by simpa using hlen.symm)
    have hv : 2 ≤ m.factorization p := (hp.pow_dvd_iff_le_factorization hm).mp hmd
    have he := (card_split hp hm).symm.trans hc
    obtain ⟨k, hk, hkval⟩ := (Nat.dvd_prime_pow hp).mp (Dvd.intro _ he)
    interval_cases k
    · simp at hkval; omega
    · rw [pow_one] at hkval
      have ht : (m / p ^ m.factorization p).divisors.card = p := by
        rw [hkval, pow_two] at he
        exact Nat.eq_of_mul_eq_mul_left hp.pos he
      obtain ⟨q, hq, hqpow⟩ := pow_of_prime_card (Nat.ordCompl_pos p hm).ne' hp ht
      have hne : q ≠ p := by
        intro h
        subst q
        apply Nat.not_dvd_ordCompl hp hm
        change p ∣ m / p ^ m.factorization p
        rw [hqpow]
        simpa using pow_dvd_pow p (show 1 ≤ p - 1 by omega)
      have hmp := (Nat.ordProj_mul_ordCompl_eq_self m p).symm
      change m = p ^ m.factorization p * (m / p ^ m.factorization p) at hmp
      rw [hqpow, show m.factorization p = p - 1 by omega, ← mul_pow] at hmp
      have hlow := (Nat.lt_digits_length_iff (b := 10) (k := p ^ 2 - 1) (by decide) m).mp
        (by rw [hlen]; exact Nat.sub_lt (pow_pos hp.pos _) (by decide))
      have hhi := (Nat.digits_length_le_iff (b := 10) (k := p ^ 2) (by decide) m).mp hlen.le
      exact ⟨q, hq, hne, hmp ▸ hlow, hmp ▸ hhi⟩
    · rw [hkval] at he
      have ht : (m / p ^ m.factorization p).divisors.card = 1 :=
        Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) (he.trans (Nat.mul_one (p ^ 2)).symm)
      have ht1 := of_card_one (Nat.ordCompl_pos p hm).ne' ht
      have hmp := (Nat.ordProj_mul_ordCompl_eq_self m p).symm
      change m = p ^ m.factorization p * (m / p ^ m.factorization p) at hmp
      rw [ht1, mul_one, show m.factorization p = p ^ 2 - 1 by omega] at hmp
      exact False.elim (power_misses_digits hp h5 (hmp ▸ hlen))

set_option maxRecDepth 8000 in
private theorem small_intervals {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (h11 : p < 11) :
    PrimeInterval p := by
  interval_cases p
  · exact ⟨200003, by norm_num, by decide, by decide +kernel, by decide +kernel⟩
  · norm_num at hp
  · exact ⟨14285717, by norm_num, by decide, by decide +kernel, by decide +kernel⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp

/-- Prime-square parameters reduce to an explicit interval for a second prime. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 11 ≤ p → PrimeInterval p

/-- Odd parameters outside the prime-square family. -/
def H2 : Prop := ∀ n : ℕ, 0 < n → Odd n → ¬ Squarefree n → ¬ 3 ∣ n →
    (¬ ∃ p : ℕ, p.Prime ∧ n = p ^ 2) →
    ∃ m : ℕ, n ∣ m ∧ (Nat.digits 10 m).length = n ∧ m.divisors.card = n

theorem main : H1 → H2 → OMA.R_oeis_a182750_R1.H3 := by
  intro h₁ h₂ n hn ho hs h3
  by_cases h : ∃ p : ℕ, p.Prime ∧ n = p ^ 2
  · obtain ⟨p, hp, rfl⟩ := h
    have hp5 : 5 ≤ p := by
      have hp2 := hp.two_le
      by_contra! hsmall
      interval_cases p
      · norm_num at ho
      · norm_num at h3
      · norm_num at hp
    apply (prime_square_iff hp hp5).mp
    by_cases hlarge : 11 ≤ p
    · exact h₁ p hp hlarge
    · exact small_intervals hp hp5 (by omega)
  · exact h₂ n hn ho hs h3 h

end OMA.R_oeis_a182750_R1_H3_R1
