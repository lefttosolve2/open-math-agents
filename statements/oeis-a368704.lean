import Mathlib

/-!
# A368704: greatest k whose arithmetic derivative is the n-th
primorial

Source: https://oeis.org/A368704
Credit: @gaudinfrederic

Definition (OEIS): `a(n)` is the greatest integer `k` whose arithmetic
derivative `A003415(k)` equals `A002110(n)`, the `n`-th primorial, and
`0` if no such `k` exists.

Conjecture (verbatim in the entry): the formula "`a(n) = p*q`, where
`p`, `q` are primes, `p + q = A002110(n)`" carries the caveat "[This
depends on Goldbach's conjecture being valid, at least on primorials,
for which there is strong empirical evidence though.]" `main` states
that Goldbach-type claim for primorials: every `n`-th primorial with
`n > 1` is a sum of two primes.

## Encoding

* `primorial n` is the product of the first `n` primes
  (`primorial 0 = 1`, `primorial 1 = 2`, `primorial 2 = 6`), matching
  `A002110`.
* For `n > 1`, `primorial n` is an even integer `≥ 6`, and the stated
  claim is exactly Goldbach restricted to primorials.
-/

namespace OMA.S_oeis_a368704

/-- The `n`-th primorial: the product of the first `n` primes. -/
def primorial (n : ℕ) : ℕ :=
  ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i

/-- The claim in A368704 on which the displayed formula depends:
every primorial `A002110(n)` with `n > 1` is a sum of two
primes. -/
theorem main :
    ∀ n : ℕ, 1 < n →
      ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = primorial n := by
  sorry

end OMA.S_oeis_a368704
