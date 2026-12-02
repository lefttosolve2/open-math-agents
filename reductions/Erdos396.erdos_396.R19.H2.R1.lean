import OMAReductions.R_Erdos396_erdos_396_R19
import Mathlib

-- Reduction Erdos396.erdos_396.R19.H2.R1 of step Erdos396.erdos_396.R19.H2
-- Credit: @LiJiaHua1024

/-!
Splits the shifted exponent-doubling core along the primorial-power progression
`(∏ q ∈ (Finset.Icc 1 (2 * k + 2)).filter Nat.«Prime», q ^ (k + 1)) ∣ n + 1`:
- `H1`: automatic small-prime (`p ≤ 2 * k + 2`) central-binomial valuation
  clearance along that primorial-power progression;
- `H2`: existence of `n > k` in that progression satisfying shifted
  exponent-doubling `p ^ (2 * (n.descFactorial (k + 1)).factorization p) ∣
  (n - (k + 1)).centralBinom` for all primes `p > 2 * k + 2` dividing
  `n.descFactorial (k + 1)`.
-/

namespace OMA.R_Erdos396_erdos_396_R19_H2_R1

open Finset
open scoped BigOperators

/-- Automatic small-prime (`p ≤ 2 * k + 2`) central-binomial valuation
clearance along the primorial-power progression `M ∣ n + 1`. -/
def H1 : Prop :=
  ∀ k n : ℕ, k < n →
    (∏ q ∈ (Finset.Icc 1 (2 * k + 2)).filter Nat.«Prime», q ^ (k + 1)) ∣ n + 1 →
    ∀ p : ℕ, p.«Prime» → p ≤ 2 * k + 2 →
      (n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p

/-- Large-prime (`p > 2 * k + 2`) shifted exponent-doubling core along the
primorial-power progression `M ∣ n + 1`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ,
    k < n ∧
    (∏ q ∈ (Finset.Icc 1 (2 * k + 2)).filter Nat.«Prime», q ^ (k + 1)) ∣ n + 1 ∧
    ∀ p : ℕ, p.«Prime» → 2 * k + 2 < p → p ∣ n.descFactorial (k + 1) →
      p ^ (2 * (n.descFactorial (k + 1)).factorization p) ∣ (n - (k + 1)).centralBinom

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R19.H2 := by
  dsimp only [H1, H2, OMA.R_Erdos396_erdos_396_R19.H2]
  intro h1 h2 k _
  obtain ⟨n, hkn, hdiv, hbig⟩ := h2 k
  exact ⟨n, hkn, h1 k n hkn hdiv, hbig⟩

end OMA.R_Erdos396_erdos_396_R19_H2_R1
