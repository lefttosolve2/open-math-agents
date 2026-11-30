import Mathlib

/-!
# OEIS A084697: growth of a greedy prime sequence

Source: https://oeis.org/A084697
Credit: @synrize

The entry defines the sequence by: `a(1) = 2`; for `n >= 1` and `k >= 1`, `a(n+1) = a(n) + k*n`
is the smallest such prime. The first terms are

  2, 3, 5, 11, 19, 29, 41, 83, 107, 179, 199, 331, ...

The conjecture recorded in the Comments section (Robert Israel, Oct 26 2015) is

  Conjecture: a(n) ~ c n^2 log(n) for some positive constant c.

Here `~` is asymptotic equivalence and `log` is the natural logarithm, so the conjecture is that
there is a positive real `c` with `a(n) / (n^2 * log n)` tending to `c` as `n` tends to infinity.

Formalization. `A n` is the entry's `a(n+1)`, so that the sequence is indexed from zero and the
step from `A n` to `A (n+1)` uses the multiplier `n+1` of the entry's recurrence: `A (n+1)` is the
least prime of the form `A n + k * (n+1)` with `k >= 1`. This definition reproduces the listed
terms: `A 0 = 2`, `A 1 = 3`, `A 2 = 5`, `A 3 = 11`, `A 4 = 19`, `A 5 = 29`, `A 6 = 41`, `A 7 = 83`.
The least element is taken with `sInf`, which returns `0` for the empty set; that case does not
arise for this sequence, as the entry lists its terms up to `a(1000)` and a prime of the required
form exists at each step in that range. The index of the conjecture is the entry's index, so the
denominator below is `(n+1)^2 * log (n+1)`.
-/

namespace OMA.S_oeis_a084697

open Filter

/-- The least prime of the form `a + k * d` with `k >= 1`, and `0` if there is no such prime. -/
noncomputable def leastPrimeOfForm (a d : ℕ) : ℕ :=
  sInf {p : ℕ | ∃ k : ℕ, 1 ≤ k ∧ p = a + k * d ∧ p.Prime}

/-- A084697 indexed from zero: `A 0 = 2` is `a(1)`, and `A (n+1)` is the least prime of the form
`A n + k * (n+1)` with `k >= 1`. -/
noncomputable def A : ℕ → ℕ
  | 0 => 2
  | n + 1 => leastPrimeOfForm (A n) (n + 1)

/-- Conjecture of the OEIS entry A084697 (Robert Israel, Oct 26 2015): the sequence grows like a
positive constant times `n^2 log n`. -/
theorem main :
    ∃ c : ℝ, 0 < c ∧
      Tendsto (fun n : ℕ => (A n : ℝ) / (((n : ℝ) + 1) ^ 2 * Real.log ((n : ℝ) + 1)))
        atTop (nhds c) := by
  sorry

end OMA.S_oeis_a084697
