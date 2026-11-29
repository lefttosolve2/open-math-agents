import Mathlib

/-!
# A182590: a primality criterion for exponents of Mersenne numbers

Source: https://oeis.org/A182590
Related sequence: https://oeis.org/A046800
Credit: @rkanjani

A182590 counts the distinct prime divisors p of 2^n - 1 for which n divides
p - 1. A046800 counts all distinct prime divisors of 2^n - 1. The conjecture
recorded by Thomas Ordowski on September 8, 2017 says that equality of these
counts forces n to be prime.

The range n >= 2 is the offset of A182590. Nat.primeFactors counts each
prime only once. The divisibility condition expresses p = k*n + 1 for primes
p. This follows the sequence title and its PARI formula; the older Mathematica
sample, which weights prime multiplicities, is not the stated sequence.
-/

namespace OMA.S_oeis_a182590

theorem main :
    ∀ n : ℕ, 2 ≤ n →
      ((2 ^ n - 1).primeFactors.filter (fun p => n ∣ p - 1)).card =
        (2 ^ n - 1).primeFactors.card →
      n.Prime := by
  sorry

end OMA.S_oeis_a182590

