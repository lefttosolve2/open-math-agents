import Mathlib

/-!
# A067319: `n` such that `phi(n)^phi(n) + 1` is prime

Source: https://oeis.org/A067319
Credit: @gaudinfrederic

Definition (OEIS): "Numbers n such that phi(n)^phi(n)+1 is prime."

Comment (verbatim in the entry, D. Hickerson): "It is conjectured that
the sequence of Fermat primes (A019434) is complete; if so then this
sequence is complete: Suppose that x is a positive integer for which
x^x+1 is prime. If x has an odd prime factor p, then x^x + 1 =
(x^(x/p))^p + 1 is divisible by x^(x/p) + 1, so it is not prime. So x
must be a power of 2. Hence x^x is also a power of 2, so x^x+1 is a
Fermat prime. If there are no Fermat primes beyond the known ones (as
is widely believed), then x must be 1, 2, or 4. Letting x=phi(n), it
is easy to see that n must be one of the numbers listed."

`main` states this conjectured completeness: `phi(n)^phi(n)+1` is
prime iff `n ∈ {1,2,3,4,5,6,8,10,12}`.

## Encoding

* `phi` is `Nat.totient`. The hypothesis `1 ≤ n` is needed since
  `Nat.totient 0 = 0` and `0 ^ 0 + 1 = 2` is prime, while `0` is not
  a term (the source lists positive numbers).
-/

namespace OMA.S_oeis_a067319

/-- The conjectured completeness of A067319 (equivalent to the
completeness of the Fermat primes): `phi(n)^phi(n)+1` is prime iff
`n` is one of the nine listed terms. -/
theorem main :
    {n : ℕ | 1 ≤ n ∧ (Nat.totient n ^ Nat.totient n + 1).Prime} =
      {1, 2, 3, 4, 5, 6, 8, 10, 12} := by
  sorry

end OMA.S_oeis_a067319
