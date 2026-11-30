import Mathlib

/-!
# A247253: the primes occur in the Yellowstone permutation in their natural order

Source: https://oeis.org/A247253
Credit: @Jakeybakeypants

A098550 (the Yellowstone permutation) is defined by a(n) = n if n <= 3, otherwise
a(n) is the smallest number not occurring earlier having at least one common
factor with a(n-2), but none with a(n-1). It is known to be a permutation of the
positive integers. A251239(n) is the index of the n-th prime in A098550, and
A247253(n) = A251239(n+1) - A251239(n).

Comments section of the entry:
  Conjecture 1: a(n) > 0, since presumably primes occur in A098550 in natural
  order.

That is: for every n, the prime prime(n) occurs in A098550 before prime(n+1);
equivalently, whenever two terms of A098550 are primes, the smaller prime has
the smaller index. (The entry's Conjecture 3, that a(n) - 1 is the number of
composite terms between prime(n) and prime(n+1) in A098550, is the same
assertion, since every term other than 1 is prime or composite.)

Formalization.
* The sequence is indexed from 0, so `a 0 = 1`, `a 1 = 2`, `a 2 = 3` are the
  OEIS terms a(1), a(2), a(3), and for `n ≥ 3` the term `a n` is the least
  positive integer different from all earlier terms that has a common factor
  with `a (n - 2)` and is coprime to `a (n - 1)`. These conditions determine
  the sequence uniquely, and the shift of index does not affect the order of
  appearance.
* `main`: for any such sequence, if `a i` and `a j` are primes with
  `a i < a j`, then `i < j`.
-/

namespace OMA.S_oeis_a247253

/-- `a` is the Yellowstone permutation A098550 (indexed from 0). -/
def IsYellowstone (a : ℕ → ℕ) : Prop :=
  a 0 = 1 ∧ a 1 = 2 ∧ a 2 = 3 ∧
    ∀ n : ℕ, 3 ≤ n →
      IsLeast {k : ℕ | 0 < k ∧ (∀ i : ℕ, i < n → a i ≠ k) ∧
        1 < Nat.gcd k (a (n - 2)) ∧ Nat.gcd k (a (n - 1)) = 1} (a n)

/-- Conjecture 1 of A247253: the primes occur in the Yellowstone permutation in
their natural order. -/
theorem main : ∀ a : ℕ → ℕ, IsYellowstone a →
    ∀ i j : ℕ, (a i).Prime → (a j).Prime → a i < a j → i < j := by
  sorry

end OMA.S_oeis_a247253
