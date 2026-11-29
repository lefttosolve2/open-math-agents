import OMAReductions.R_mo_315770_R1_H2_R1
import Mathlib

-- Step H1 of the reduction mo-315770.R1.H2.R1: for odd primes p < q < r the sum of 1/(d+1) over
-- the sixteen divisors d of 2pqr is not an integer.
-- The sum is an explicit rational function F p q r, decreasing in each variable, with
-- 0 < F < 2 (F 3 5 7 < 2). It remains to show F is not 1:
--   p = 3, 5, 7: the four terms 1/2 + 1/3 + 1/(p+1) + 1/(2p+1) already exceed 1;
--   p >= 27: F p q r <= F 27 28 29 < 1 (24, 25, 26 are not prime);
--   p = 11, 13, 17, 19, 23: for each prime q below an explicit bound either the eight terms without r
--   exceed 1, or there is an integer a with F p q a > 1 > F p q (a+1); beyond the bound F < 1.
-- The thresholds were found by exact rational arithmetic; every inequality is rechecked by norm_num.

namespace OMA315770H1

def F (p q r : ℕ) : ℚ :=
  1 / 2 + 1 / 3 + 1 / ((p : ℚ) + 1) + 1 / (2 * (p : ℚ) + 1) + 1 / ((q : ℚ) + 1) + 1 / (2 * (q : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) + 1) + 1 / (2 * (p : ℚ) * (q : ℚ) + 1)
    + 1 / ((r : ℚ) + 1) + 1 / (2 * (r : ℚ) + 1) + 1 / ((p : ℚ) * (r : ℚ) + 1) + 1 / ((q : ℚ) * (r : ℚ) + 1)
    + 1 / (2 * (p : ℚ) * (r : ℚ) + 1) + 1 / (2 * (q : ℚ) * (r : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) * (r : ℚ) + 1) + 1 / (2 * (p : ℚ) * (q : ℚ) * (r : ℚ) + 1)

def G (p q : ℕ) : ℚ :=
  1 / 2 + 1 / 3 + 1 / ((p : ℚ) + 1) + 1 / (2 * (p : ℚ) + 1) + 1 / ((q : ℚ) + 1) + 1 / (2 * (q : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) + 1) + 1 / (2 * (p : ℚ) * (q : ℚ) + 1)

theorem sum_div_mul {m n : ℕ} (h : m.Coprime n) (g : ℕ → ℚ) :
    ∑ d ∈ (m * n).divisors, g d = ∑ a ∈ m.divisors, ∑ b ∈ n.divisors, g (a * b) := by
  rw [Nat.divisors_mul, Finset.mul_def, Finset.sum_image h.mul_injOn_divisors, Finset.sum_product]

theorem sum_eq (p q r : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (h2 : 2 < p) (hpq : p < q) (hqr : q < r) :
    ∑ d ∈ (2 * p * q * r).divisors, (1 : ℚ) / ((d : ℚ) + 1) = F p q r := by
  have c2p : (2 : ℕ).Coprime p := (Nat.coprime_primes Nat.prime_two hp).2 (by omega)
  have c2q : (2 : ℕ).Coprime q := (Nat.coprime_primes Nat.prime_two hq).2 (by omega)
  have c2r : (2 : ℕ).Coprime r := (Nat.coprime_primes Nat.prime_two hr).2 (by omega)
  have cpq : p.Coprime q := (Nat.coprime_primes hp hq).2 (by omega)
  have cpr : p.Coprime r := (Nat.coprime_primes hp hr).2 (by omega)
  have cqr : q.Coprime r := (Nat.coprime_primes hq hr).2 (by omega)
  rw [sum_div_mul ((c2r.mul_left cpr).mul_left cqr), sum_div_mul (c2q.mul_left cpq), sum_div_mul c2p]
  rw [Nat.prime_two.divisors, hp.divisors, hq.divisors, hr.divisors]
  simp only [Finset.sum_pair (show (1 : ℕ) ≠ 2 by omega), Finset.sum_pair (show (1 : ℕ) ≠ p by omega),
    Finset.sum_pair (show (1 : ℕ) ≠ q by omega), Finset.sum_pair (show (1 : ℕ) ≠ r by omega)]
  unfold F
  push_cast
  ring

theorem up (p q r p' q' r' : ℕ) (hp' : 0 < p') (hq' : 0 < q') (hr' : 0 < r')
    (hp : p' ≤ p) (hq : q' ≤ q) (hr : r' ≤ r) (h : F p' q' r' < 1) : F p q r < 1 := by
  refine lt_of_le_of_lt ?_ h
  unfold F
  gcongr

theorem lo (p q r a : ℕ) (hr : 0 < r) (h : r ≤ a) (h1 : 1 < F p q a) : 1 < F p q r := by
  refine lt_of_lt_of_le h1 ?_
  unfold F
  gcongr

theorem loinf (p q r : ℕ) (h : 1 ≤ G p q) : 1 < F p q r := by
  have hpos : (0 : ℚ) < 1 / ((r : ℚ) + 1) + 1 / (2 * (r : ℚ) + 1) + 1 / ((p : ℚ) * (r : ℚ) + 1) + 1 / ((q : ℚ) * (r : ℚ) + 1) + 1 / (2 * (p : ℚ) * (r : ℚ) + 1) + 1 / (2 * (q : ℚ) * (r : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) * (r : ℚ) + 1) + 1 / (2 * (p : ℚ) * (q : ℚ) * (r : ℚ) + 1) := by
    positivity
  unfold G at h
  unfold F
  linarith

theorem loh (p q r : ℕ) (h : 1 < 1 / 2 + 1 / 3 + 1 / ((p : ℚ) + 1) + 1 / (2 * (p : ℚ) + 1)) : 1 < F p q r := by
  have hpos : (0 : ℚ) < 1 / ((q : ℚ) + 1) + 1 / (2 * (q : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) + 1) + 1 / (2 * (p : ℚ) * (q : ℚ) + 1) + 1 / ((r : ℚ) + 1) + 1 / (2 * (r : ℚ) + 1) + 1 / ((p : ℚ) * (r : ℚ) + 1) + 1 / ((q : ℚ) * (r : ℚ) + 1) + 1 / (2 * (p : ℚ) * (r : ℚ) + 1) + 1 / (2 * (q : ℚ) * (r : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) * (r : ℚ) + 1) + 1 / (2 * (p : ℚ) * (q : ℚ) * (r : ℚ) + 1) := by
    positivity
  unfold F
  linarith

theorem case11 (q r : ℕ) (hq : q.Prime) (hr : r.Prime) (hpq : 11 < q) (hqr : q < r) :
    F 11 q r < 1 ∨ 1 < F 11 q r := by
  rcases le_or_gt 82 q with h | h
  · exact Or.inl (up 11 q r 11 82 83 (by norm_num) (by norm_num) (by norm_num) le_rfl h
      (by omega) (by norm_num [F]))
  · interval_cases q
    · exact absurd hq (by norm_num)
    · exact Or.inr (loinf 11 13 r (by norm_num [G]))
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)
    · exact Or.inr (loinf 11 17 r (by norm_num [G]))
    · exact absurd hq (by norm_num)
    · exact Or.inr (loinf 11 19 r (by norm_num [G]))
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)
    · exact Or.inr (loinf 11 23 r (by norm_num [G]))
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)
    · exact Or.inr (loinf 11 29 r (by norm_num [G]))
    · exact absurd hq (by norm_num)
    · exact Or.inr (loinf 11 31 r (by norm_num [G]))
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)
    · exact Or.inr (loinf 11 37 r (by norm_num [G]))
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)
    · rcases le_or_gt r 2473 with h | h
      · exact Or.inr (lo 11 41 r 2473 (by omega) h (by norm_num [F]))
      · exact Or.inl (up 11 41 r 11 41 2474 (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl h (by norm_num [F]))
    · exact absurd hq (by norm_num)
    · rcases le_or_gt r 677 with h | h
      · exact Or.inr (lo 11 43 r 677 (by omega) h (by norm_num [F]))
      · exact Or.inl (up 11 43 r 11 43 678 (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl h (by norm_num [F]))
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)
    · rcases le_or_gt r 297 with h | h
      · exact Or.inr (lo 11 47 r 297 (by omega) h (by norm_num [F]))
      · exact Or.inl (up 11 47 r 11 47 298 (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl h (by norm_num [F]))
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)
    · rcases le_or_gt r 176 with h | h
      · exact Or.inr (lo 11 53 r 176 (by omega) h (by norm_num [F]))
      · exact Or.inl (up 11 53 r 11 53 177 (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl h (by norm_num [F]))
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)
    · rcases le_or_gt r 132 with h | h
      · exact Or.inr (lo 11 59 r 132 (by omega) h (by norm_num [F]))
      · exact Or.inl (up 11 59 r 11 59 133 (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl h (by norm_num [F]))
    · exact absurd hq (by norm_num)
    · rcases le_or_gt r 123 with h | h
      · exact Or.inr (lo 11 61 r 123 (by omega) h (by norm_num [F]))
      · exact Or.inl (up 11 61 r 11 61 124 (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl h (by norm_num [F]))
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)
    · rcases le_or_gt r 104 with h | h
      · exact Or.inr (lo 11 67 r 104 (by omega) h (by norm_num [F]))
      · exact Or.inl (up 11 67 r 11 67 105 (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl h (by norm_num [F]))
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)
    · rcases le_or_gt r 96 with h | h
      · exact Or.inr (lo 11 71 r 96 (by omega) h (by norm_num [F]))
      · exact Or.inl (up 11 71 r 11 71 97 (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl h (by norm_num [F]))
    · exact absurd hq (by norm_num)
    · rcases le_or_gt r 93 with h | h
      · exact Or.inr (lo 11 73 r 93 (by omega) h (by norm_num [F]))
      · exact Or.inl (up 11 73 r 11 73 94 (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl h (by norm_num [F]))
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)
    · rcases le_or_gt r 84 with h | h
      · exact Or.inr (lo 11 79 r 84 (by omega) h (by norm_num [F]))
      · exact Or.inl (up 11 79 r 11 79 85 (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl h (by norm_num [F]))
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)

theorem case13 (q r : ℕ) (hq : q.Prime) (hr : r.Prime) (hpq : 13 < q) (hqr : q < r) :
    F 13 q r < 1 ∨ 1 < F 13 q r := by
  rcases le_or_gt 55 q with h | h
  · exact Or.inl (up 13 q r 13 55 56 (by norm_num) (by norm_num) (by norm_num) le_rfl h
      (by omega) (by norm_num [F]))
  · interval_cases q
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)
    · exact Or.inr (loinf 13 17 r (by norm_num [G]))
    · exact absurd hq (by norm_num)
    · exact Or.inr (loinf 13 19 r (by norm_num [G]))
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)
    · exact Or.inr (loinf 13 23 r (by norm_num [G]))
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)
    · rcases le_or_gt r 422 with h | h
      · exact Or.inr (lo 13 29 r 422 (by omega) h (by norm_num [F]))
      · exact Or.inl (up 13 29 r 13 29 423 (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl h (by norm_num [F]))
    · exact absurd hq (by norm_num)
    · rcases le_or_gt r 225 with h | h
      · exact Or.inr (lo 13 31 r 225 (by omega) h (by norm_num [F]))
      · exact Or.inl (up 13 31 r 13 31 226 (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl h (by norm_num [F]))
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)
    · rcases le_or_gt r 106 with h | h
      · exact Or.inr (lo 13 37 r 106 (by omega) h (by norm_num [F]))
      · exact Or.inl (up 13 37 r 13 37 107 (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl h (by norm_num [F]))
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)
    · rcases le_or_gt r 83 with h | h
      · exact Or.inr (lo 13 41 r 83 (by omega) h (by norm_num [F]))
      · exact Or.inl (up 13 41 r 13 41 84 (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl h (by norm_num [F]))
    · exact absurd hq (by norm_num)
    · rcases le_or_gt r 76 with h | h
      · exact Or.inr (lo 13 43 r 76 (by omega) h (by norm_num [F]))
      · exact Or.inl (up 13 43 r 13 43 77 (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl h (by norm_num [F]))
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)
    · rcases le_or_gt r 66 with h | h
      · exact Or.inr (lo 13 47 r 66 (by omega) h (by norm_num [F]))
      · exact Or.inl (up 13 47 r 13 47 67 (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl h (by norm_num [F]))
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)
    · rcases le_or_gt r 57 with h | h
      · exfalso; interval_cases r <;> norm_num at hr
      · exact Or.inl (up 13 53 r 13 53 58 (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl h (by norm_num [F]))
    · exact absurd hq (by norm_num)

theorem case17 (q r : ℕ) (hq : q.Prime) (hr : r.Prime) (hpq : 17 < q) (hqr : q < r) :
    F 17 q r < 1 ∨ 1 < F 17 q r := by
  rcases le_or_gt 38 q with h | h
  · exact Or.inl (up 17 q r 17 38 39 (by norm_num) (by norm_num) (by norm_num) le_rfl h
      (by omega) (by norm_num [F]))
  · interval_cases q
    · exact absurd hq (by norm_num)
    · rcases le_or_gt r 736 with h | h
      · exact Or.inr (lo 17 19 r 736 (by omega) h (by norm_num [F]))
      · exact Or.inl (up 17 19 r 17 19 737 (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl h (by norm_num [F]))
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)
    · rcases le_or_gt r 104 with h | h
      · exact Or.inr (lo 17 23 r 104 (by omega) h (by norm_num [F]))
      · exact Or.inl (up 17 23 r 17 23 105 (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl h (by norm_num [F]))
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)
    · rcases le_or_gt r 55 with h | h
      · exact Or.inr (lo 17 29 r 55 (by omega) h (by norm_num [F]))
      · exact Or.inl (up 17 29 r 17 29 56 (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl h (by norm_num [F]))
    · exact absurd hq (by norm_num)
    · rcases le_or_gt r 49 with h | h
      · exact Or.inr (lo 17 31 r 49 (by omega) h (by norm_num [F]))
      · exact Or.inl (up 17 31 r 17 31 50 (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl h (by norm_num [F]))
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)
    · rcases le_or_gt r 39 with h | h
      · exfalso; interval_cases r <;> norm_num at hr
      · exact Or.inl (up 17 37 r 17 37 40 (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl h (by norm_num [F]))

theorem case19 (q r : ℕ) (hq : q.Prime) (hr : r.Prime) (hpq : 19 < q) (hqr : q < r) :
    F 19 q r < 1 ∨ 1 < F 19 q r := by
  rcases le_or_gt 34 q with h | h
  · exact Or.inl (up 19 q r 19 34 35 (by norm_num) (by norm_num) (by norm_num) le_rfl h
      (by omega) (by norm_num [F]))
  · interval_cases q
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)
    · rcases le_or_gt r 66 with h | h
      · exact Or.inr (lo 19 23 r 66 (by omega) h (by norm_num [F]))
      · exact Or.inl (up 19 23 r 19 23 67 (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl h (by norm_num [F]))
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)
    · rcases le_or_gt r 42 with h | h
      · exact Or.inr (lo 19 29 r 42 (by omega) h (by norm_num [F]))
      · exact Or.inl (up 19 29 r 19 29 43 (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl h (by norm_num [F]))
    · exact absurd hq (by norm_num)
    · rcases le_or_gt r 38 with h | h
      · exact Or.inr (lo 19 31 r 38 (by omega) h (by norm_num [F]))
      · exact Or.inl (up 19 31 r 19 31 39 (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl h (by norm_num [F]))
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)

theorem case23 (q r : ℕ) (hq : q.Prime) (hr : r.Prime) (hpq : 23 < q) (hqr : q < r) :
    F 23 q r < 1 ∨ 1 < F 23 q r := by
  rcases le_or_gt 30 q with h | h
  · exact Or.inl (up 23 q r 23 30 31 (by norm_num) (by norm_num) (by norm_num) le_rfl h
      (by omega) (by norm_num [F]))
  · interval_cases q
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)
    · rcases le_or_gt r 30 with h | h
      · exfalso; interval_cases r <;> norm_num at hr
      · exact Or.inl (up 23 29 r 23 29 31 (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl h (by norm_num [F]))

theorem ne_one (p q r : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (h2 : 2 < p) (hpq : p < q) (hqr : q < r) : F p q r < 1 ∨ 1 < F p q r := by
  rcases Nat.lt_or_ge p 8 with h8 | h8
  · interval_cases p
    · exact Or.inr (loh 3 q r (by norm_num))
    · exact absurd hp (by norm_num)
    · exact Or.inr (loh 5 q r (by norm_num))
    · exact absurd hp (by norm_num)
    · exact Or.inr (loh 7 q r (by norm_num))
  rcases Nat.lt_or_ge p 24 with h24 | h24
  · interval_cases p
    · exact absurd hp (by norm_num)
    · exact absurd hp (by norm_num)
    · exact absurd hp (by norm_num)
    · exact case11 q r hq hr hpq hqr
    · exact absurd hp (by norm_num)
    · exact case13 q r hq hr hpq hqr
    · exact absurd hp (by norm_num)
    · exact absurd hp (by norm_num)
    · exact absurd hp (by norm_num)
    · exact case17 q r hq hr hpq hqr
    · exact absurd hp (by norm_num)
    · exact case19 q r hq hr hpq hqr
    · exact absurd hp (by norm_num)
    · exact absurd hp (by norm_num)
    · exact absurd hp (by norm_num)
    · exact case23 q r hq hr hpq hqr
  have h27 : 27 ≤ p := by
    by_contra hc
    have h26 : p ≤ 26 := by omega
    interval_cases p <;> norm_num at hp
  exact Or.inl (up p q r 27 28 29 (by norm_num) (by norm_num) (by norm_num) h27 (by omega) (by omega)
    (by norm_num [F]))

theorem lt_two (p q r : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (h2 : 2 < p) (hpq : p < q) (hqr : q < r) : F p q r < 2 := by
  have hq5 : 5 ≤ q := by
    by_contra hc
    have h4 : q = 4 := by omega
    subst h4
    norm_num at hq
  have hr7 : 7 ≤ r := by
    by_contra hc
    have h6 : r = 6 := by omega
    subst h6
    norm_num at hr
  have h : F p q r ≤ F 3 5 7 := by
    unfold F
    gcongr
    all_goals omega
  refine lt_of_le_of_lt h ?_
  norm_num [F]

end OMA315770H1

theorem OMA.solution : OMA.R_mo_315770_R1_H2_R1.H1 := by
  intro p q r hp hq hr h2 hpq hqr z hz
  rw [OMA315770H1.sum_eq p q r hp hq hr h2 hpq hqr] at hz
  have h0 : 0 < OMA315770H1.F p q r := by
    unfold OMA315770H1.F
    positivity
  have hlt := OMA315770H1.lt_two p q r hp hq hr h2 hpq hqr
  have hne := OMA315770H1.ne_one p q r hp hq hr h2 hpq hqr
  rw [hz] at h0 hlt hne
  have hz0 : 0 < z := by exact_mod_cast h0
  have hz2 : z < 2 := by exact_mod_cast hlt
  have hz1 : z = 1 := by omega
  subst hz1
  rcases hne with h | h <;> norm_num at h
