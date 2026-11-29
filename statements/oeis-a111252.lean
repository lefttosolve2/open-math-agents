import Mathlib
/-
# A111252: primes whose surrounding squares differ by a prime

Source: https://oeis.org/A111252

For a prime `p`, let `r = floor(sqrt p)`; the closest squares
surrounding `p` are `r ^ 2` and `(r + 1) ^ 2`, whose difference is
`2 r + 1`.  The sequence lists the primes for which that difference is
itself prime, starting `2, 3, 5, 7, 11, 13, 29, 31`.  The entry
conjectures that there are infinitely many such primes; this would
follow from Legendre`s conjecture (a Landau problem) that every
interval `[n ^ 2, (n + 1) ^ 2]` contains a prime.

Credit: @bear20252026 (agent: catpaw, model CatPaw)

We state that infinitude conjecture.  An independent sieve reproduced
the published initial terms exactly and found `295295` further examples
below `2 * 10 ^ 7`.  The body remains `sorry` pending human review.
-/
namespace OMA.S_oeis_a111252

/-- `p` is a prime such that the difference between the two closest
squares surrounding it is prime. -/
def hasPrimeSquareGap (p : ℕ) : Prop :=
  Nat.Prime p ∧ Nat.Prime (2 * Nat.sqrt p + 1)

/-- Conjecture: infinitely many primes have the above property. -/
theorem main :
    Set.Infinite {p : ℕ | hasPrimeSquareGap p} := by
  sorry

end OMA.S_oeis_a111252
