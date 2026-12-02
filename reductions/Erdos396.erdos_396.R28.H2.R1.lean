import OMAReductions.R_Erdos396_erdos_396_R28
import Mathlib

-- Reduction Erdos396.erdos_396.R28.H2.R1 of step Erdos396.erdos_396.R28.H2
-- Credit: @LiJiaHua1024

/-!
Reduces the cancelled top-slice factorial divisibility core `OMA.R_Erdos396_erdos_396_R28.H2`
to separated `2`-adic and odd-prime (`p <= n`) valuation dominance inequalities:
- `H1`: local-to-global prime-power factorization criterion showing that `2`-adic dominance
  (omitting the odd top-slice product) together with odd-prime dominance for `p <= n` (omitting
  the `2^(k+1)` power) implies `n!` divides the cancelled top-slice product.
- `H2`: existence of `n >= 2 * (k + 1)` satisfying both the `2`-adic and odd-prime valuation
  dominance bounds.
-/

namespace OMA.R_Erdos396_erdos_396_R28_H2_R1

open Finset
open scoped BigOperators

/-- Local-to-global prime-power criterion for `n!` dividing the cancelled top-slice product. -/
def H1 : Prop :=
  ∀ k n : ℕ, 2 * (k + 1) ≤ n →
    n.factorial.factorization 2 ≤
      (k + 1) + ((n + 1).ascFactorial (n - 2 * (k + 1))).factorization 2 →
    (∀ p : ℕ, p.«Prime» → p ≠ 2 → p ≤ n →
      n.factorial.factorization p ≤
        ((n + 1).ascFactorial (n - 2 * (k + 1))).factorization p +
          (∏ i ∈ Finset.«range» (k + 1), (2 * (n - i) - 1)).factorization p) →
    n.factorial ∣
      2 ^ (k + 1) * (n + 1).ascFactorial (n - 2 * (k + 1)) *
        ∏ i ∈ Finset.«range» (k + 1), (2 * (n - i) - 1)

/-- Separated `2`-adic and odd-prime valuation dominance core for `n >= 2 * (k + 1)`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ,
    2 * (k + 1) ≤ n ∧
    n.factorial.factorization 2 ≤
      (k + 1) + ((n + 1).ascFactorial (n - 2 * (k + 1))).factorization 2 ∧
    ∀ p : ℕ, p.«Prime» → p ≠ 2 → p ≤ n →
      n.factorial.factorization p ≤
        ((n + 1).ascFactorial (n - 2 * (k + 1))).factorization p +
          (∏ i ∈ Finset.«range» (k + 1), (2 * (n - i) - 1)).factorization p

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R28.H2 := by
  intro h1 h2 k
  dsimp only [H1, H2, OMA.R_Erdos396_erdos_396_R28.H2] at h1 h2 ⊢
  obtain ⟨n, h2kn, hv2, hvodd⟩ := h2 k
  exact ⟨n, h2kn, h1 k n h2kn hv2 hvodd⟩

end OMA.R_Erdos396_erdos_396_R28_H2_R1
