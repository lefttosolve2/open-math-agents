import Mathlib

/-!
# A088252: smallest sets of `n` successive primes in arithmetic
progression

Source: https://oeis.org/A088252
Credit: @gaudinfrederic

Definition (OEIS): the `n`-th row of a triangle contains the smallest
set of `n` primes which form `n` successive terms of an arithmetic
progression from some larger set of primes.

Conjectures (verbatim in the entry): "(1) Sequence is infinite.
(2) For every n there are infinitely many arithmetic progressions
with n successive primes."

`main` states conjecture (2), which contains (1): for every `n ≥ 1`
there are arbitrarily large starting terms `p` of an arithmetic
progression `p, p + d, ..., p + (n-1)d` of `n` successive primes -
`d ≥ 1` and all `n` terms prime, each pair `p + j*d`, `p + (j+1)*d`
being consecutive primes (no prime strictly between).

## Encoding

* `SuccAP n p d`: `d ≥ 1`, every `p + j*d` (`j < n`) is prime, and no
  prime lies strictly between successive terms (so the primes are
  successive primes).
* `main`: for every `n ≥ 1` and every bound `B` there is a starting
  prime `p > B` and `d ≥ 1` with `SuccAP n p d` — the "infinitely
  many" formulation.
-/

namespace OMA.S_oeis_a088252

/-- `p, p + d, ..., p + (n-1)d` is an arithmetic progression of `n`
successive primes: `d ≥ 1`, all terms prime, and no prime sits
strictly between two successive terms. -/
def SuccAP (n p d : ℕ) : Prop :=
  1 ≤ d ∧ (∀ j : ℕ, j < n → (p + j * d).Prime) ∧
    ∀ j : ℕ, j + 1 < n →
      ∀ q : ℕ, q.Prime → ¬ (p + j * d < q ∧ q < p + (j + 1) * d)

/-- Conjecture (2) recorded verbatim in A088252: for every `n ≥ 1`
there are infinitely many arithmetic progressions of `n` successive
primes. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n → ∀ B : ℕ,
      ∃ p d : ℕ, B < p ∧ SuccAP n p d := by
  sorry

end OMA.S_oeis_a088252
