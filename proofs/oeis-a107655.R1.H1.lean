import OMAReductions.R_oeis_a107655_R1
import Mathlib

/-!
Explicit witnesses for every exponent from 1 to 16. Each witness is a prime, a product of two
distinct primes, or a product p ^ 2 * q * r with distinct primes; the totient and the number of
divisors of such products are computed by multiplicativity.
-/

namespace A107655Bounded

private theorem card_div_prime {p : ℕ} (hp : p.Prime) : p.divisors.card = 2 := by
  rw [hp.divisors, Finset.card_pair hp.one_lt.ne]

private theorem card_div_sq {p : ℕ} (hp : p.Prime) : (p ^ 2).divisors.card = 3 := by
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]

private theorem two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p ≠ q) :
    (p * q).totient = (p - 1) * (q - 1) ∧ (p * q).divisors.card = 4 := by
  have hc : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr h
  refine ⟨?_, ?_⟩
  · rw [Nat.totient_mul hc, Nat.totient_prime hp, Nat.totient_prime hq]
  · rw [hc.card_divisors_mul, card_div_prime hp, card_div_prime hq]

private theorem sq_two_primes {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    (p ^ 2 * q * r).totient = p * (p - 1) * (q - 1) * (r - 1) ∧
      (p ^ 2 * q * r).divisors.card = 12 := by
  have h1 : Nat.Coprime (p ^ 2) q := Nat.Coprime.pow_left 2 ((Nat.coprime_primes hp hq).mpr hpq)
  have h2 : Nat.Coprime (p ^ 2 * q) r :=
    Nat.Coprime.mul_left (Nat.Coprime.pow_left 2 ((Nat.coprime_primes hp hr).mpr hpr))
      ((Nat.coprime_primes hq hr).mpr hqr)
  refine ⟨?_, ?_⟩
  · rw [Nat.totient_mul h2, Nat.totient_mul h1, Nat.totient_prime_pow hp (by norm_num),
      Nat.totient_prime hq, Nat.totient_prime hr]
    norm_num
  · rw [h2.card_divisors_mul, h1.card_divisors_mul, card_div_sq hp, card_div_prime hq,
      card_div_prime hr]

private theorem wP (n p : ℕ) (hp : p.Prime) (h : p - 1 = 2 ^ n) (hb : p < 14 ^ n) :
    ∃ m : ℕ, 1 < m ∧ m.totient = m.divisors.card ^ n ∧ m < 14 ^ n :=
  ⟨p, hp.one_lt, by rw [Nat.totient_prime hp, card_div_prime hp, h], hb⟩

private theorem wPQ (n p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (h : (p - 1) * (q - 1) = 4 ^ n) (hb : p * q < 14 ^ n) :
    ∃ m : ℕ, 1 < m ∧ m.totient = m.divisors.card ^ n ∧ m < 14 ^ n := by
  obtain ⟨h1, h2⟩ := two_primes hp hq hne
  exact ⟨p * q, Nat.one_lt_mul_iff.mpr ⟨hp.pos, hq.pos, Or.inl hp.one_lt⟩, by rw [h1, h2, h], hb⟩

private theorem wSQ (n p q r : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (h : p * (p - 1) * (q - 1) * (r - 1) = 12 ^ n) (hb : p ^ 2 * q * r < 14 ^ n) :
    ∃ m : ℕ, 1 < m ∧ m.totient = m.divisors.card ^ n ∧ m < 14 ^ n := by
  obtain ⟨h1, h2⟩ := sq_two_primes hp hq hr hpq hpr hqr
  refine ⟨p ^ 2 * q * r, ?_, by rw [h1, h2, h], hb⟩
  have := hp.two_le
  have := hq.pos
  have := hr.pos
  calc 1 < 2 ^ 2 * 1 * 1 := by norm_num
    _ ≤ p ^ 2 * q * r := by gcongr <;> omega

end A107655Bounded

open A107655Bounded in
theorem OMA.solution : OMA.R_oeis_a107655_R1.H1 := by
  intro n h1 h17
  interval_cases n
  · exact wP 1 3 (by norm_num) (by norm_num) (by norm_num)
  · exact wP 2 5 (by norm_num) (by norm_num) (by norm_num)
  · exact wPQ 3 5 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wP 4 17 (by norm_num) (by norm_num) (by norm_num)
  · exact wPQ 5 5 257 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wPQ 6 17 257 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wSQ 7 3 577 10369 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  · exact wP 8 257 (by norm_num) (by norm_num) (by norm_num)
  · exact wPQ 9 5 65537 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wPQ 10 17 65537 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wSQ 11 2 472393 786433 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wPQ 12 257 65537 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wSQ 13 3 629857 28311553 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wSQ 14 3 1769473 120932353 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wSQ 15 2 63700993 120932353 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wP 16 65537 (by norm_num) (by norm_num) (by norm_num)
