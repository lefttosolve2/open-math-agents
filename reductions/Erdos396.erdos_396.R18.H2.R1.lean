import OMAReductions.R_Erdos396_erdos_396_R18
import Mathlib

-- Reduction Erdos396.erdos_396.R18.H2.R1 of step Erdos396.erdos_396.R18.H2
-- Credit: @LiJiaHua1024

/-!
Splits `OMA.R_Erdos396_erdos_396_R18.H2` along the primorial-power progression
`(∏ q ∈ (Finset.Icc 1 (k + 2)).filter Nat.«Prime», q ^ (k + 1)) ∣ n + 1`:
- `H1`: automatic binary factor `2 ^ (k + 1) ∣ n + 1` and small odd-prime (`p ≤ k + 1`)
  double-factorial valuation clearance along that progression;
- `H2`: existence of `n > k` in that primorial-power progression satisfying the odd
  double-factorial valuation bound for all large odd primes `p > k + 1` dividing
  `n.descFactorial (k + 1)`.
-/

namespace OMA.R_Erdos396_erdos_396_R18_H2_R1

open Finset
open scoped BigOperators

/-- Automatic binary clearance `2 ^ (k + 1) ∣ n + 1` and small odd-prime (`p ≤ k + 1`)
double-factorial valuation clearance along the primorial-power progression. -/
def H1 : Prop :=
  ∀ k n : ℕ, k < n →
    (∏ q ∈ (Finset.Icc 1 (k + 2)).filter Nat.«Prime», q ^ (k + 1)) ∣ n + 1 →
    2 ^ (k + 1) ∣ n + 1 ∧
    ∀ p : ℕ, p.«Prime» → p ≠ 2 → p ≤ k + 1 → p ∣ n.descFactorial (k + 1) →
      (n.descFactorial (k + 1)).factorization p + (n.factorial).factorization p ≤
        ∑ j ∈ Finset.«range» n, (2 * j + 1).factorization p

/-- Large odd-prime (`p > k + 1`) double-factorial valuation core along the primorial-power
progression `(∏ q ∈ (Finset.Icc 1 (k + 2)).filter Nat.«Prime», q ^ (k + 1)) ∣ n + 1`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ,
    k < n ∧
    (∏ q ∈ (Finset.Icc 1 (k + 2)).filter Nat.«Prime», q ^ (k + 1)) ∣ n + 1 ∧
    ∀ p : ℕ, p.«Prime» → k + 1 < p → p ≠ 2 → p ∣ n.descFactorial (k + 1) →
      (n.descFactorial (k + 1)).factorization p + (n.factorial).factorization p ≤
        ∑ j ∈ Finset.«range» n, (2 * j + 1).factorization p

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R18.H2 := by
  intro h1 h2 k hbin
  obtain ⟨n, hkn, hdiv, hbig⟩ := h2 k
  obtain ⟨h2pow, hsmall⟩ := h1 k n hkn hdiv
  refine ⟨n, hkn, hbin n hkn h2pow, fun p hp hp2 hpdvd => ?_⟩
  by_cases hle : p ≤ k + 1
  · exact hsmall p hp hp2 hle hpdvd
  · exact hbig p hp (by omega) hp2 hpdvd

end OMA.R_Erdos396_erdos_396_R18_H2_R1
