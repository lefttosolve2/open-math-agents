import Mathlib

/-!
# A128276: least product of n odd primes all of whose "halved
divisor-sums" are prime

Source: https://oeis.org/A128276
Credit: @gaudinfrederic

Definition (OEIS): `a(n)` is the least product `m = p1 * p2 * ... * pn`
of `n` odd primes such that for all divisors `d` of `2 * m`,
`d + 2 * m / d` is prime.

Conjecture (verbatim in the entry): "(C. Pomerance) The prime k-tuple
conjecture implies a(n) exists for all n." `main` states the
conjectured existence: such an `m` exists for every `n ≥ 1`.

## Encoding

* A product of `n` odd primes is `m` odd and squarefree with exactly
  `n` prime factors: `Squarefree m ∧ Odd m ∧ m.primeFactors.card = n`.
* The divisor condition is stated verbatim: every `d ∣ 2 * m`
  satisfies `Nat.Prime (d + 2 * m / d)`.
-/

namespace OMA.S_oeis_a128276

/-- The conjecture in A128276 implied by the prime k-tuple conjecture
(Pomerance): for every `n ≥ 1` there is a product `m` of `n` odd
primes such that `d + 2 * m / d` is prime for every divisor `d` of
`2 * m`. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, Squarefree m ∧ Odd m ∧
      (Nat.primeFactors m).card = n ∧
      ∀ d : ℕ, d ∣ 2 * m → Nat.Prime (d + 2 * m / d) := by
  sorry

end OMA.S_oeis_a128276
