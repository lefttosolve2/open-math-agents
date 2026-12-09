import Mathlib

/-!
# OEIS A187810: Smallest prime(m) with exactly three primes in (prime(m)*n, prime(m+1)*n)

Source: https://oeis.org/A187810
OEIS authors: Vladimir Shevelev and Peter J. C. Moses
Credit: Sudharsan Rajendiran

The OEIS conjecture assumes infinitely many twin primes and starts at the
fourth term (`n = 5`). When a qualifying interval exists, `a n` is its
least starting prime. Otherwise `sInf ∅ = 0` in `ℕ`, so `a n = 2` and the
first disjunct of `main` holds. The OEIS definition presupposes existence.

Conventions: primes are indexed from `0` by `Nat.nth Nat.Prime`; the index `m` is an `sInf`; the
number of primes in the open interval is a `Finset.Ioo` count. A lesser twin prime is a prime `p`
with `p + 2` prime.
-/

namespace OMA.S_oeis_a187810

/-- The `m`-th prime, indexed from `0`. -/
noncomputable def pr (m : ℕ) : ℕ := Nat.nth Nat.Prime m

/-- The number of primes in the open interval `(pr m * n, pr (m+1) * n)`. -/
noncomputable def cnt (n m : ℕ) : ℕ :=
  ((Finset.Ioo (pr m * n) (pr (m + 1) * n)).filter Nat.Prime).card

/-- A187810(n): the smallest `pr m` whose interval contains exactly 3 primes. -/
noncomputable def a (n : ℕ) : ℕ := pr (sInf {m : ℕ | cnt n m = 3})

theorem main :
    Set.Infinite {p : ℕ | p.Prime ∧ (p + 2).Prime} →
      ∀ n : ℕ, 5 ≤ n → a n = 2 ∨ ((a n).Prime ∧ (a n + 2).Prime) := by
  sorry

end OMA.S_oeis_a187810
