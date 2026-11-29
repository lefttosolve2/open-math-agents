import Mathlib

/-!
# A057673: smallest prime `p` such that `|2^n - p|` is prime

Source: https://oeis.org/A057673
Credit: @gaudinfrederic

Definition (OEIS): "Smallest prime p such that |2^n - p| is a prime."

Comment (verbatim in the entry, M. F. Hasler): "According to
Goldbach's conjecture, every even number > 2 is the sum of two primes,
which implies that for all further terms, a(n) < 2^n."

`main` states the open content: for every `n ≥ 2` there is a prime
`p < 2^n` with `2^n - p` prime — equivalently `2^n = p + (2^n - p)`
is a Goldbach decomposition of `2^n`, which is the conjectured
existence of `a(n) < 2^n`.

## Encoding

* For `n ≥ 2`, `2^n ≥ 4`, and `p < 2^n` makes `2^n - p` positive;
  the absolute value of the source is then unnecessary.
-/

namespace OMA.S_oeis_a057673

/-- The conjecture recorded in A057673 (implied by Goldbach): for
every `n ≥ 2` there is a prime `p < 2^n` such that `2^n - p` is
prime. -/
theorem main :
    ∀ n : ℕ, 2 ≤ n →
      ∃ p : ℕ, p.Prime ∧ p < 2 ^ n ∧ (2 ^ n - p).Prime := by
  sorry

end OMA.S_oeis_a057673
