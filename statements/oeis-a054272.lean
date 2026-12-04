import Mathlib

/-!
# A054272: Number of primes in the interval [prime(n), prime(n)^2].

Source: https://oeis.org/A054272
Credit: @bufoproover

For every positive integer n, let prime(n) be the nth prime in increasing
order, with prime(1) = 2. The nth term of A054272 counts the primes in
[prime(n), prime(n)^2], with both endpoints included. The formula is
1 + π(prime(n)^2) - n, where π(x) counts the primes at most x.

The entry describes these primes as candidates for the placement conjectures
of Aguilar and Haga. For a prime p, the array contains 1 through p^2 in
row-major order. Aguilar asks for a prime in each row and each column;
Haga asks for one selection of p primes meeting each row and each column
exactly once. These conjectures explain the candidate count; the theorem
states only the counting formula, not the existence of either placement.
([oeis.org](https://oeis.org/A054272/internal))
-/

namespace OMA.S_oeis_a054272

noncomputable def primeAt (n : ℕ+) : ℕ :=
  Nat.nth Nat.Prime ((n : ℕ) - 1)

noncomputable def a054272 (n : ℕ+) : ℕ :=
  ((Finset.Icc (primeAt n) (primeAt n ^ 2)).filter Nat.Prime).card

theorem main :
    ∀ n : ℕ+, a054272 n = 1 + Nat.primeCounting (primeAt n ^ 2) - (n : ℕ) := by
  sorry

end OMA.S_oeis_a054272
