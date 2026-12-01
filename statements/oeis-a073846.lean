import Mathlib

/-!
# OEIS A073846: nine orbits of the primes / non-primes interleaving never repeat

Source: https://oeis.org/A073846

A073846 is the sequence `1, 2, 4, 3, 6, 5, 8, 7, 9, 11, 10, 13, …` with `a(1) = 1`, every odd-indexed term a
non-prime and every even-indexed term a prime: `a(2n - 1)` is the `n`-th non-prime `1, 4, 6, 8, 9, …` (A018252)
and `a(2n)` is the `n`-th prime (A000040).
Conjecture (Chayim Lowen, Aug 12 2015): under iteration of `a`, the orbits of `34, 42, 50, 60, 74, 82, 86, 88, 98`
include infinitely many distinct values (their periods are nonexistent, infinite), rather than being periodic.

Conventions. `nonprime n` and `prime n` are the `n`-th positive non-prime and the `n`-th prime, counted from `0`, so
that `a (2 * n + 1) = nonprime n` and `a (2 * n + 2) = prime n`; `a 0 = 0`. The orbit of `n` is the range of
`k ↦ a^[k] n`, and it includes infinitely many distinct values when that range is infinite.
-/

namespace OMA.S_oeis_a073846

/-- The `n`-th positive non-prime, counted from `0`: `1, 4, 6, 8, 9, …`. -/
noncomputable def nonprime (n : ℕ) : ℕ := Nat.nth (fun m => 0 < m ∧ ¬ m.Prime) n

/-- The `n`-th prime, counted from `0`: `2, 3, 5, 7, …`. -/
noncomputable def prime (n : ℕ) : ℕ := Nat.nth Nat.Prime n

/-- A073846. -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else if n % 2 = 1 then nonprime (n / 2) else prime (n / 2 - 1)

/-- The orbit of `n` under `a`. -/
def orbit (n : ℕ) : Set ℕ := Set.range (fun k : ℕ => a^[k] n)

theorem main : ∀ n ∈ ({34, 42, 50, 60, 74, 82, 86, 88, 98} : Finset ℕ), (orbit n).Infinite := by
  sorry

end OMA.S_oeis_a073846
