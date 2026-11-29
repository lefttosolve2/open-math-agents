import Mathlib

/-!
# Equal prime counts in consecutive square intervals

Source: https://oeis.org/A144264
Credit: @stoyanov-x

OEIS A014085 counts the primes from `n^2` through `(n+1)^2`.
OEIS A144264 lists the `n` for which consecutive such counts are equal.
-/

namespace OMA.S_oeis_a144264

/-- OEIS A014085: the number of primes in the interval
`n^2 <= p <= (n + 1)^2`. -/
def primesInSquareInterval (n : ℕ) : ℕ :=
  ((Finset.Icc (n ^ 2) ((n + 1) ^ 2)).filter Nat.Prime).card

/-- **OEIS A144264 conjecture.** Infinitely often, consecutive square
intervals contain the same number of primes. -/
theorem main :
    Set.Infinite {n : ℕ |
      primesInSquareInterval n = primesInSquareInterval (n + 1)} := by
  sorry

end OMA.S_oeis_a144264
