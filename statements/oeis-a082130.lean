import Mathlib

/-!
# A082130: `k` such that `2k - 1` and `2k + 1` are semiprimes

Source: https://oeis.org/A082130
Credit: @gaudinfrederic

Definition (OEIS): "Numbers k such that 2*k-1 and 2*k+1 are
semiprimes."

Comment (verbatim in the entry, R. Israel): "Let p and q be distinct
odd primes, and take a and b so that a*p - b*q = 1. Dickson's
conjecture implies there are infinitely many k such that 2*a+k*q and
2*b+k*p are prime, in which case n = a*p + (k*q*p-1)/2 is in the
sequence with 2*n-1 = (2*b+k*p)*q and 2*n+1 = (2*a+k*q)*p."

`main` states the implied assertion: the sequence is infinite.

## Encoding

* Semiprime means a product of two primes (not necessarily distinct),
  written `∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p * q = m`.
-/

namespace OMA.S_oeis_a082130

/-- The assertion recorded in A082130 (implied by Dickson's
conjecture): there are infinitely many `k` such that `2k - 1` and
`2k + 1` are both semiprimes. -/
theorem main :
    {k : ℕ | (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p * q = 2 * k - 1) ∧
      (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p * q = 2 * k + 1)}.Infinite := by
  sorry

end OMA.S_oeis_a082130
