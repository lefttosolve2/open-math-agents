import OMAReductions.R_mo_315770_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Reduction mo-315770.R1.H2.R1.H2.R1.H2.R1.H2.R1 of step mo-315770.R1.H2.R1.H2.R1.H2.R1.H2 (MathOverflow 315770, the even remainder with at least four
-- distinct primes, hypothesis H2 of reduction mo-315770.R1.H2.R1.H2.R1.H2.R1). Each H becomes its own step once this file
-- is accepted.
--
-- What main does: it splits off the family n = 2 p q r s (odd primes p < q < r < s) from the step.
--
--   H1: the step for n = 2 p q r s. This is a FINITE CHECK, strictly easier than the step: the divisor sum is an
--       explicit 32-term F p q r s, antitone in each prime. With p, q, r fixed, F = A + T(s) where A is the sum for
--       2 p q r and c/(s+1) < T(s) < c/s with c = sigma(2pqr)/(2pqr), so F can equal an integer T only at the single
--       value s = floor(c/(T - A)). Uniform bounds leave 66 prefixes (p, q) with p <= 31 and 6228 odd r in total; for
--       each one a kernel computation in ℕ confirms F(t) > T > F(t+1) at that value. Checked numerically in exact
--       rational arithmetic (thr2pqrs.py): no failure. A full Lean proof is submitted as the child step.
--   H2: the step outside that family.
--
-- Tested: the step has no counterexample for 1 <= n < 6*10^10 (float search, near hits checked exactly).
-- H1 and H2 are sub-cases of the step, so they are tested on the same range.
--
-- Source: Z.-W. Sun, MathOverflow 315770, conjecture (i); open.

namespace OMA.R_mo_315770_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- n = 2 p q r s with odd primes p < q < r < s.
def H1 : Prop :=
  ∀ p q r s : ℕ, p.Prime → q.Prime → r.Prime → s.Prime → 2 < p → p < q → q < r → r < s →
    ∀ z : ℤ, ∑ d ∈ (2 * p * q * r * s).divisors, (1 : ℚ) / ((d : ℚ) + 1) ≠ z

-- The step outside n = 2 p q r s.
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → 3 ≤ n.primeFactors.card →
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3 ≤ p ∧ p < q ∧ n = 2 * p * q) →
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3 ≤ p ∧ p < q ∧ n = 4 * p * q) →
    (¬ ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 2 < p ∧ p < q ∧ q < r ∧ n = 2 * p * q * r) →
    (¬ ∃ k q e : ℕ, k ∣ n ∧ q.Prime ∧ 0 < e ∧ q ^ e ∣ n / k + 1 ∧ k ≤ q ^ e ∧
      n < (q ^ e + k) * (q ^ e - 1)) →
    Even n →
    (¬ ∃ a p q : ℕ, 3 ≤ a ∧ p.Prime ∧ q.Prime ∧ 3 ≤ p ∧ p < q ∧ n = 2 ^ a * p * q) →
    (¬ ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 2 < p ∧ p < q ∧ q < r ∧ n = 4 * p * q * r) →
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 < p ∧ 2 < q ∧ p ≠ q ∧ n = 2 * p * q ^ 2) →
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 < p ∧ 2 < q ∧ p ≠ q ∧ n = 4 * p * q ^ 2) →
    (¬ ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 2 < a ∧ a < b ∧ b < c ∧
      (n = 2 * a ^ 2 * b * c ∨ n = 2 * a * b ^ 2 * c ∨ n = 2 * a * b * c ^ 2)) →
    (¬ ∃ a b k : ℕ, a.Prime ∧ b.Prime ∧ 2 < a ∧ a < b ∧ 3 ≤ k ∧
      (n = 2 * a * b ^ k ∨ n = 2 * a ^ k * b)) →
    (¬ ∃ a p q : ℕ, 3 ≤ a ∧ p.Prime ∧ q.Prime ∧ 2 < p ∧ 2 < q ∧ p ≠ q ∧ n = 2 ^ a * p * q ^ 2) →
    4 ≤ n.primeFactors.card →
    (¬ ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 2 < p ∧ p < q ∧ q < r ∧ r < s ∧
      n = 2 * p * q * r * s) →
    ∀ z : ℤ, ∑ d ∈ n.divisors, (1 : ℚ) / ((d : ℚ) + 1) ≠ z

theorem main : H1 → H2 → OMA.R_mo_315770_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn hcard x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 z
  by_cases kf : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 2 < p ∧ p < q ∧ q < r ∧ r < s ∧
      n = 2 * p * q * r * s
  · obtain ⟨p, q, r, s, hp, hq, hr, hs, tp, hpq, hqr, hrs, rfl⟩ := kf
    exact h1 p q r s hp hq hr hs tp hpq hqr hrs z
  · exact h2 n hn hcard x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 kf z

end OMA.R_mo_315770_R1_H2_R1_H2_R1_H2_R1_H2_R1
