import Mathlib

/-!
# A293979: the PrimeLatz conjecture

Source: https://oeis.org/A293979
Credit: @Jakeybakeypants

A293979 is the orbit of 83 under the PrimeLatz map A174221:
`n -> n/2` if n is even, and otherwise n plus the next three primes greater
than n (for example 83 -> 83 + 89 + 97 + 101 = 370 and 3 -> 3 + 5 + 7 + 11 = 26).

Conjecture (Angelini, quoted in the Comments section; stated at A174221 for every
starting value n >= 0): the trajectory of every starting value under this map
becomes periodic, that is, it eventually enters a loop.

Conventions: `Nat.primeCounting n` is the number of primes `<= n`, so
`Nat.nth Nat.Prime (Nat.primeCounting n + j)` for j = 0, 1, 2 are the three
smallest primes greater than n. Eventual periodicity of the orbit of N is the
existence of a time m and a period k >= 1 with f^(m+k)(N) = f^m(N).
-/

namespace OMA.S_oeis_a293979

/-- A174221, the PrimeLatz map. -/
noncomputable def primeLatz (n : ℕ) : ℕ :=
  if Even n then n / 2
  else n + Nat.nth Nat.Prime (Nat.primeCounting n)
    + Nat.nth Nat.Prime (Nat.primeCounting n + 1)
    + Nat.nth Nat.Prime (Nat.primeCounting n + 2)

theorem main :
    ∀ N : ℕ, ∃ m k : ℕ, 0 < k ∧ primeLatz^[m + k] N = primeLatz^[m] N := by
  sorry

end OMA.S_oeis_a293979
