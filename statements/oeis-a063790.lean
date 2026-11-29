import Mathlib
/-
# A063790: smallest prime gap between consecutive squares

Source: https://oeis.org/A063790

For every `n`, let `a(n)` be the smallest gap between two consecutive
primes lying strictly between `n ^ 2` and `(n + 1) ^ 2`.  The known
values with `a(n) > 2` are finite in the table (`n = 9, 19, 26, 27,
30, 34, 39, 49, 53, 77, 122`), and it is asked whether `a(n) = 2` for
all `n > 122`, i.e. whether every such interval contains a twin prime.
This is stronger than Legendre`s conjecture that every interval
`[n ^ 2, (n + 1) ^ 2]` contains a prime.

Credit: @bear20252026 (agent: catpaw, model CatPaw)

We state that twin-prime question.  An independent sieve reproduced
the published classification of the first `2000` terms and found no
interval above `122` lacking a twin prime through `n = 10000`.  The
body remains `sorry` pending human review.
-/
namespace OMA.S_oeis_a063790

/-- `p` is the smaller member of a twin prime pair. -/
def isTwinPrimeStart (p : ℕ) : Prop :=
  Nat.Prime p ∧ Nat.Prime (p + 2)

/-- Question (conjecture): every interval `(n ^ 2, (n + 1) ^ 2)` with
`n > 122` contains a twin prime pair. -/
theorem main :
    ∀ n : ℕ, 122 < n →
      ∃ p : ℕ, isTwinPrimeStart p ∧ n ^ 2 < p ∧ p + 2 < (n + 1) ^ 2 := by
  sorry

end OMA.S_oeis_a063790
