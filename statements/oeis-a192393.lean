import Mathlib

/-!
# A192393: primes in the interval just below a semiprime

Source: https://oeis.org/A192393
Credit: @synrize

`s n` is the `n`-th semiprime, i.e. the `n`-th product of two primes (A001358, offset 1, so
`s 1 = 4`). `a n` is the number of primes in the half-open interval
`[s n - sqrt (s n), s n)`; for example `a 1 = 2` because `s 1 = 4` and
`[4 - 2, 4) = [2, 4)` contains the primes 2 and 3 (`a 2 = 1` because `s 2 = 6` and
`[6 - sqrt 6, 6)` contains only 5, and so on).

The entry records the following conjecture of Charles R. Greathouse IV (Jun 29 2011):
`a(n) ~ sqrt(n log log n / (log n)^3)`.

Reading of the source:
* `semiprime n` is `Nat.nth IsSemiprime (n - 1)`, the `n`-th number that is a product of two
  primes, counted from `n = 1` (so `semiprime 1 = 4`, `semiprime 2 = 6`, `semiprime 3 = 9`).
* The interval is the half-open real interval `[s - sqrt s, s)`: a prime `p` is counted when
  `(s : ℝ) - sqrt s ≤ p` and `p < s`, which is the reading used by the program given in the
  entry (a count of primes `p` with `ceil (s - sqrt s) ≤ p ≤ s - 1`).
* The asymptotic statement `a(n) ~ sqrt(n log log n / (log n)^3)` is read as the quotient of the
  two sides tending to `1`, i.e. `Asymptotics.IsEquivalent`; the right-hand side is
  `sqrt (n * log (log n) / (log n)^3)` with `n` the index, as written in the entry.
-/

namespace OMA.S_oeis_a192393

/-- A semiprime: a product of two primes (with repetition allowed). These are the terms of
A001358, starting 4, 6, 9, 10, 14, 15, 21, 22, 25, 26, ... -/
def IsSemiprime (n : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p * q

/-- The `n`-th semiprime, offset 1: `semiprime 1 = 4`, `semiprime 2 = 6`, `semiprime 3 = 9`. -/
noncomputable def semiprime (n : ℕ) : ℕ := Nat.nth IsSemiprime (n - 1)

/-- A192393: the number of primes in the half-open interval
`[semiprime n - sqrt (semiprime n), semiprime n)`. -/
noncomputable def a (n : ℕ) : ℕ :=
  ((Finset.range (semiprime n)).filter
      (fun p : ℕ => p.Prime ∧ (semiprime n : ℝ) - Real.sqrt (semiprime n) ≤ (p : ℝ))).card

/-- Conjecture (Charles R. Greathouse IV, Jun 29 2011, as recorded in A192393):
`a(n) ~ sqrt(n log log n / (log n)^3)`. -/
theorem main :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ =>
        Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)) / (Real.log (n : ℝ)) ^ 3)) := by
  sorry

end OMA.S_oeis_a192393
