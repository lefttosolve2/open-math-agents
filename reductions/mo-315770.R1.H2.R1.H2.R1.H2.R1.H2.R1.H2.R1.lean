import OMAReductions.R_mo_315770_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Reduction mo-315770.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 of step mo-315770.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2 (MathOverflow
-- 315770, the even remainder with at least four distinct primes outside n = 2 p q r s, hypothesis H2 of reduction
-- mo-315770.R1.H2.R1.H2.R1.H2.R1.H2.R1). Each H becomes its own step once this file is accepted.
--
-- What main does: it splits off the family n = 2^a p q r (a >= 3, odd primes p < q < r) from the step.
--
--   H1: the step for n = 2^a p q r with a >= 3. This is a FINITE CHECK, strictly easier than the step: the divisor
--       sum is an explicit sum G(a, p, q, r) of 8 (a + 1) unit fractions, antitone in each prime, increasing in a,
--       with an exact geometric tail bound in a. It always lies in (1, 3), and in (1, 2) once p >= 7, so only the
--       value 2 needs excluding. For fixed p, q the sum can equal 2 at one value of r only (the sum is
--       A + T(r) with c/(r+1) < T(r) < c/r), so a kernel computation in ℕ confirms G(t) > 2 > G(t+2) at that value
--       for each of the 15 remaining prefixes (p = 3 with odd q in [5, 27], p = 5 with q in [7, 11]), all a >= 3
--       at once (exponent depth up to 14). Checked numerically in exact rational arithmetic (thr2a.py): no failure.
--       A full Lean proof is submitted as the child step.
--   H2: the step outside that family.
--
-- Tested: the step has no counterexample for 1 <= n < 6*10^10 (float search, near hits checked exactly).
-- H1 and H2 are sub-cases of the step, so they are tested on the same range. Up to 3*10^7, H1 contains 7 of the
-- 8 values of the step not settled by the earlier proved families (8396456 = 8*47*137*163 is the first).
--
-- Source: Z.-W. Sun, MathOverflow 315770, conjecture (i); open.

namespace OMA.R_mo_315770_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- n = 2^a p q r with a >= 3 and odd primes p < q < r.
def H1 : Prop :=
  ∀ a p q r : ℕ, 3 ≤ a → p.Prime → q.Prime → r.Prime → 2 < p → p < q → q < r →
    ∀ z : ℤ, ∑ d ∈ (2 ^ a * p * q * r).divisors, (1 : ℚ) / ((d : ℚ) + 1) ≠ z

-- The step outside n = 2^a p q r.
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
    (¬ ∃ a p q r : ℕ, 3 ≤ a ∧ p.Prime ∧ q.Prime ∧ r.Prime ∧ 2 < p ∧ p < q ∧ q < r ∧
      n = 2 ^ a * p * q * r) →
    ∀ z : ℤ, ∑ d ∈ n.divisors, (1 : ℚ) / ((d : ℚ) + 1) ≠ z

theorem main : H1 → H2 → OMA.R_mo_315770_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn hcard x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 z
  by_cases kf : ∃ a p q r : ℕ, 3 ≤ a ∧ p.Prime ∧ q.Prime ∧ r.Prime ∧ 2 < p ∧ p < q ∧ q < r ∧
      n = 2 ^ a * p * q * r
  · obtain ⟨a, p, q, r, ha, hp, hq, hr, tp, hpq, hqr, rfl⟩ := kf
    exact h1 a p q r ha hp hq hr tp hpq hqr z
  · exact h2 n hn hcard x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 kf z

end OMA.R_mo_315770_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
