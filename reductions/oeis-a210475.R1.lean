import OMAStatements.S_oeis_a210475
import Mathlib

/-!
# Reduction `oeis-a210475.R1`: split off a finite range

The conjecture says that for every `n >= 12` the number `a n` (the least prime
`p = 1 mod 4` whose interval `(p*n, nextP p*n)` contains exactly one prime
`= 1 mod 4`) is the lesser of a pair of cousin primes, i.e. `a n` and `a n + 4`
are prime.

We split it into

* `H1`: the finitely many cases `12 <= n <= 25`, checked computationally by
  evaluating `a n` and the two primality tests;
* `H2`: the remaining open range `25 < n`.

No numeric fact is assumed in this file: `main` is a pure case split.
-/

namespace OMA.R_oeis_a210475_R1

/-- The finitely many cases `12 <= n <= 25`. -/
def H1 : Prop :=
  ∀ n : ℕ, 12 ≤ n → n ≤ 25 →
    (OMA.S_oeis_a210475.a n).Prime ∧ (OMA.S_oeis_a210475.a n + 4).Prime

/-- The remaining open range `25 < n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 25 < n →
    (OMA.S_oeis_a210475.a n).Prime ∧ (OMA.S_oeis_a210475.a n + 4).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a210475.main := by
  intro h1 h2 n hn
  by_cases hnle : n ≤ 25
  · exact h1 n hn hnle
  · exact h2 n (Nat.lt_of_not_ge hnle)

end OMA.R_oeis_a210475_R1
