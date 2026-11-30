import OMAReductions.R_mo_315770_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Reduction mo-315770.R1.H2.R1.H2.R1.H1.R1.H2.R1.H3.R1 of step mo-315770.R1.H2.R1.H2.R1.H1.R1.H2.R1.H3 (MathOverflow 315770, the odd remainder
-- with at least four distinct primes outside five odd primes, hypothesis H3 of reduction
-- mo-315770.R1.H2.R1.H2.R1.H1.R1.H2.R1). Each H becomes its own step once this file is accepted.
--
-- What main does: it splits off the families n = a b c d with odd primes a < b < c < d, one of them to a power k >= 3.
--
--   H1: the exponent on b, c or d. A FINITE CHECK, strictly easier than the step: for k >= K the divisor sum lies
--       between G_K and G_K + (geometric tail), both antitone in each prime; with a, b, c fixed these can meet an integer
--       T only near d = floor(c / (T - A)) (A the sum without d, c = sigma(m)/m), and where the two bounds straddle T the
--       exponent K is treated exactly and K + 1 follows. Uniform bounds leave 15 prefixes (a, b) and 234 odd values of c
--       in all (40 + 97 + 97), exponents up to 6; each is confirmed by a kernel computation in ℕ. Checked in exact
--       rational arithmetic (thrk.py): no failure. A full Lean proof is submitted as the child step.
--   H2: the exponent on the smallest prime a. Also a threshold check, but at (a, b) = (3, 13) the sum without c, d
--       crosses 1 as k grows (below 1 for small k, above 1 for large k), so the exponents are split there first.
--       Strictly easier than the step: one explicit family.
--   H3: the step outside these families.
--
-- Tested: the step has no counterexample for 1 <= n < 6*10^10 (float search, near hits checked exactly).
-- H1, H2 and H3 are sub-cases of the step, so they are tested on the same range.
--
-- Source: Z.-W. Sun, MathOverflow 315770, conjecture (i); open.

namespace OMA.R_mo_315770_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1

-- n = a b c d, odd primes a < b < c < d, with b, c or d to the power k >= 3.
def H1 : Prop :=
  ∀ a b c d k : ℕ, a.Prime → b.Prime → c.Prime → d.Prime → 2 < a → a < b → b < c → c < d → 3 ≤ k →
    ∀ n : ℕ, (n = a * b ^ k * c * d ∨ n = a * b * c ^ k * d ∨ n = a * b * c * d ^ k) →
    ∀ z : ℤ, ∑ m ∈ n.divisors, (1 : ℚ) / ((m : ℚ) + 1) ≠ z

-- n = a^k b c d, odd primes a < b < c < d, k >= 3.
def H2 : Prop :=
  ∀ a b c d k : ℕ, a.Prime → b.Prime → c.Prime → d.Prime → 2 < a → a < b → b < c → c < d → 3 ≤ k →
    ∀ z : ℤ, ∑ m ∈ (a ^ k * b * c * d).divisors, (1 : ℚ) / ((m : ℚ) + 1) ≠ z

-- The step outside these families.
def H3 : Prop :=
  ∀ n : ℕ, 0 < n → 3 ≤ n.primeFactors.card →
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3 ≤ p ∧ p < q ∧ n = 2 * p * q) →
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3 ≤ p ∧ p < q ∧ n = 4 * p * q) →
    (¬ ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 2 < p ∧ p < q ∧ q < r ∧ n = 2 * p * q * r) →
    (¬ ∃ k q e : ℕ, k ∣ n ∧ q.Prime ∧ 0 < e ∧ q ^ e ∣ n / k + 1 ∧ k ≤ q ^ e ∧
      n < (q ^ e + k) * (q ^ e - 1)) →
    Odd n →
    (¬ ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 2 < p ∧ p < q ∧ q < r ∧ r < s ∧
      n = p * q * r * s) →
    (¬ ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 2 < p ∧ p < q ∧ 2 < r ∧ p ≠ r ∧ q ≠ r ∧
      n = p * q * r ^ 2) →
    (¬ ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 2 < a ∧ a < b ∧ b < c ∧
      (n = a * b ^ 2 * c ^ 2 ∨ n = a ^ 2 * b * c ^ 2 ∨ n = a ^ 2 * b ^ 2 * c)) →
    (¬ ∃ a b c e : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ e.Prime ∧ 2 < a ∧ a < b ∧ b < c ∧ c < e ∧
      (n = a ^ 2 * b * c * e ∨ n = a * b ^ 2 * c * e ∨ n = a * b * c ^ 2 * e ∨ n = a * b * c * e ^ 2)) →
    (¬ ∃ a b c k : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 2 < a ∧ a < b ∧ b < c ∧ 3 ≤ k ∧
      (n = a * b * c ^ k ∨ n = a * b ^ k * c ∨ n = a ^ k * b * c)) →
    (¬ ∃ a b c d e : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ e.Prime ∧ 2 < a ∧ a < b ∧ b < c ∧ c < d ∧
      d < e ∧ n = a * b * c * d * e) →
    4 ≤ n.primeFactors.card →
    (¬ ∃ a b c d k : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ 2 < a ∧ a < b ∧ b < c ∧ c < d ∧ 3 ≤ k ∧
      (n = a ^ k * b * c * d ∨ n = a * b ^ k * c * d ∨ n = a * b * c ^ k * d ∨ n = a * b * c * d ^ k)) →
    ∀ z : ℤ, ∑ d ∈ n.divisors, (1 : ℚ) / ((d : ℚ) + 1) ≠ z

theorem main : H1 → H2 → H3 → OMA.R_mo_315770_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro h1 h2 h3 n hn hcard x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 h4 z
  by_cases kf : ∃ a b c d k : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ 2 < a ∧ a < b ∧ b < c ∧ c < d ∧ 3 ≤ k ∧
      (n = a ^ k * b * c * d ∨ n = a * b ^ k * c * d ∨ n = a * b * c ^ k * d ∨ n = a * b * c * d ^ k)
  · obtain ⟨a, b, c, d, k, ha, hb, hc, hd, ta, kb, kc, kd, hk, h | h⟩ := kf
    · subst h
      exact h2 a b c d k ha hb hc hd ta kb kc kd hk z
    · exact h1 a b c d k ha hb hc hd ta kb kc kd hk n h z
  · exact h3 n hn hcard x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 h4 kf z

end OMA.R_mo_315770_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
