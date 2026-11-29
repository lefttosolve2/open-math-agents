import Mathlib

/-!
# A090866: primes `p ≡ 1 (mod 4)` with `(p-1)/4` prime

Source: https://oeis.org/A090866
Credit: @gaudinfrederic

Definition (OEIS): "Primes p == 1 (mod 4) such that (p-1)/4 is
prime."

Comment (verbatim in the entry, J. Sondow): "Same as Chebyshev's
subsequence of the primes with primitive root 2, because Chebyshev
showed that 2 is a primitive root of all primes p = 4*q+1 with q
prime. If the sequence is infinite, then Artin's conjecture ('every
nonsquare positive integer n is a primitive root of infinitely many
primes q') is true for n = 2."

`main` states this open assertion verbatim: the sequence is infinite.

## Encoding

* `(p-1)/4` is natural division; for `p ≡ 1 (mod 4)` it is exact.
-/

namespace OMA.S_oeis_a090866

/-- The open assertion recorded in A090866 (implies Artin's
conjecture for `2`): there are infinitely many primes `p ≡ 1 (mod 4)`
with `(p-1)/4` prime — Chebyshev's subsequence of primes with
primitive root `2`. -/
theorem main :
    {p : ℕ | p.Prime ∧ p % 4 = 1 ∧ ((p - 1) / 4).Prime}.Infinite := by
  sorry

end OMA.S_oeis_a090866
