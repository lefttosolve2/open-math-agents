import Mathlib

/-!
# A040976: a(n) = prime(n) - 2

Source: https://oeis.org/A040976
Credit: @gaudinfrederic

Definition (OEIS): `a(n) = prime(n) - 2`, where `prime(n)` is the `n`-th
prime.

Conjecture (verbatim in the entry): "If this sequence had an infinite
number of primes, the twin prime conjecture would follow. Sequence holds
all primes in A001359." (`A001359` is the sequence of lesser of twin
primes.) `main` states that the sequence contains infinitely many
primes.

## Encoding

* `Nat.nth Nat.Prime n` is the `n`-th prime (`Nat.nth Nat.Prime 0 = 2`),
  matching the entry's `prime(n)` for `n ≥ 1`; the term `n = 0` is inert
  since `2 - 2 = 0` is not prime.
* `a(n)` prime means `prime(n) - 2` and `prime(n)` are a twin prime
  pair, so the statement is indeed the infinitude of the primes in this
  sequence, which is equivalent to the twin prime conjecture.
-/

namespace OMA.S_oeis_a040976

/-- The primes in `a(n) = prime(n) - 2` are the lesser members of twin
prime pairs; the entry's implied conjecture is that there are
infinitely many of them. -/
theorem main :
    {n : ℕ | Nat.Prime (Nat.nth Nat.Prime n - 2)}.Infinite := by
  sorry

end OMA.S_oeis_a040976
