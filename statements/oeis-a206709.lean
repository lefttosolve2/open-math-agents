import Mathlib

/-!
# A206709: Number of primes of the form b^2 + 1 for b <= 10^n

Source: https://oeis.org/A206709
Credit: @synrize

The entry (Michel Lagneau) counts, for `n >= 0`, the primes of the form `b^2 + 1` with
`b <= 10^n`; its data line starts `1, 5, 19, 112, 841, ...`.

The comment formalised here (in the `%C` section of the entry) is:

  "Conjecture: The number of primes of the form b^2 + 1 and less than n is asymptotic to
   3*n/(4*log(n))."

Reading of the source: the examples given in the entry fix the meaning of that sentence.
For the bound `X = 10^3` the entry reports `a(n) = 112` and compares it with
`3*10^3/(4*log(10^3)) = 108.573...`, and for `X = 10^4` it reports `841` against
`814.302...`. So `n` in the conjecture is the bound on the base `b`: the counting function
`X |-> #{b <= X : b^2 + 1 prime}` is asymptotic to `3*X/(4*log X)`. The OEIS sequence
`A206709` itself is this counting function evaluated at `X = 10^n`.

Conventions: the base runs over `0 <= b <= X` (the term `b = 0` contributes `1`, which is
not prime, so it is harmless); `cnt (10^2) = 19` reproduces the entry's example, whose 19 primes
are 2, 5, 17, 37, 101, 197, 257, 401, 577, 677, 1297, 1601, 2917, 3137, 4357, 5477, 7057,
8101 and 8837. The asymptotic is stated with `Filter.Tendsto` at infinity, so the finitely
many values where `log X = 0` (namely `X = 0, 1`) are irrelevant.
-/

namespace OMA.S_oeis_a206709

/-- The number of `b` with `0 <= b <= X` such that `b^2 + 1` is prime. -/
def cnt (X : ℕ) : ℕ :=
  ((Finset.range (X + 1)).filter (fun b => Nat.Prime (b ^ 2 + 1))).card

/-- A206709(n): the number of primes of the form `b^2 + 1` for `b <= 10^n`. -/
def a (n : ℕ) : ℕ := cnt (10 ^ n)

/-- The conjecture of the entry: the count of primes `b^2 + 1` with `b <= X` is asymptotic
to `3*X/(4*log X)`. -/
theorem main :
    Filter.Tendsto
      (fun X : ℕ => (cnt X : ℝ) / (3 * (X : ℝ) / (4 * Real.log (X : ℝ))))
      Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a206709

