/-
Source: https://oeis.org/A363875

OEIS A363875 consists of natural numbers k such that there is no odd natural
number whose aliquot sequence contains k, where the aliquot sequence of m is
obtained by iterating the aliquot sum s(n) = A001065(n).

Assuming the stronger form of Goldbach's conjecture (every even integer greater
than 6 is the sum of two distinct primes), a natural number k appears in the
aliquot sequences of infinitely many odd numbers if and only if k is not in
A363875 and k ≠ 5 (noting that 5 is untouchable, so 5 itself is the unique odd
number whose aliquot sequence contains 5).
-/
import Mathlib

namespace OMA.S_oeis_a363875

/-- The aliquot sum s(n) = A001065(n), defined as the sum of proper divisors of n. -/
def aliquotSum (n : ℕ) : ℕ :=
  ∑ d ∈ n.properDivisors, d

/-- Membership in OEIS A363875: no odd natural number has k in its aliquot sequence. -/
def InA363875 (k : ℕ) : Prop :=
  ¬ ∃ m : ℕ, Odd m ∧ ∃ t : ℕ, aliquotSum^[t] m = k

/-- The stronger version of Goldbach's conjecture: every even integer greater than 6
is the sum of two distinct primes. -/
def StrongGoldbach : Prop :=
  ∀ n : ℕ, Even n → 6 < n → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≠ q ∧ p + q = n

theorem main :
    StrongGoldbach →
    ∀ k : ℕ,
      (¬ InA363875 k ∧ k ≠ 5) ↔
        {m : ℕ | Odd m ∧ ∃ t : ℕ, aliquotSum^[t] m = k}.Infinite := by
  sorry

end OMA.S_oeis_a363875
