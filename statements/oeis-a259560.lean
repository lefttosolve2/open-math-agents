import Mathlib

/-!
# A259560: Primes p such that p = 2kq + 1 for k a positive integer, q an odd prime and 2k <= q - 3.

Source: https://oeis.org/A259560
Credit: @bufoproover

For every prime p, odd prime q, and positive integer k with p = 2kq + 1
and 2k ≤ q - 3, the conjecture referenced in A245664 says that p + q is
prime-partitionable with two-prime part {p, q}, and hence belongs to A245664.
The other part consists of all primes strictly less than p + q other than p
and q. ([oeis.org](https://oeis.org/A259560/internal))

The two parts must be nonempty, disjoint, and together cover the primes
strictly below p + q. For every ordered split x + y = p + q into positive
natural numbers, there must be a prime a in the first part and a prime b in
the second part such that a divides x or b divides y, possibly both. ([oeis.org](https://oeis.org/A059756))

The assertion ranges over all such triples, without using a sequence index.
All variables are natural numbers, and the subtraction in q - 3 agrees with
integer subtraction because q is an odd prime.
-/

namespace OMA.S_oeis_a259560

def IsPrimePartition (n : ℕ) (P₁ P₂ : Set ℕ) : Prop :=
  P₁.Nonempty ∧ P₂.Nonempty ∧ Disjoint P₁ P₂ ∧
    P₁ ∪ P₂ = {r : ℕ | Nat.Prime r ∧ r < n} ∧
    (∀ x y : ℕ, 0 < x → 0 < y → x + y = n →
      ∃ a ∈ P₁, ∃ b ∈ P₂, (a ∣ x) ∨ (b ∣ y))

theorem main :
    ∀ p q k : ℕ, Nat.Prime p → Nat.Prime q → Odd q → 0 < k →
      p = 2 * k * q + 1 → 2 * k ≤ q - 3 →
      IsPrimePartition (p + q) ({p, q} : Set ℕ)
        {r : ℕ | Nat.Prime r ∧ r < p + q ∧ r ≠ p ∧ r ≠ q} := by
  sorry

end OMA.S_oeis_a259560
