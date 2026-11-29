import Mathlib

/-!
# A090291: index of first occurrence of `n` in A090290, or `0`

Source: https://oeis.org/A090291
Credit: @gaudinfrederic

Definition (OEIS): "Index of first occurrence of n in A090290, or 0 if
n does not occur in A090290."

Comment (verbatim in the entry): "10^(n) - prime(a(n)) is a prime and
least such prime. Conjecture: No term is zero."

`main` states the conjecture verbatim: for every `n ≥ 1` there is a
prime `p < 10^n` such that `10^n - p` is prime — equivalently `10^n`
is a sum of two primes, the asserted non-vanishing of every term.

## Encoding

* `p < 10^n` makes `10^n - p` positive; `prime(a(n))` is just a
  prime `p`.
-/

namespace OMA.S_oeis_a090291

/-- The conjecture recorded in A090291: for every `n ≥ 1` there is a
prime `p < 10^n` such that `10^n - p` is prime. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n →
      ∃ p : ℕ, p.Prime ∧ p < 10 ^ n ∧ (10 ^ n - p).Prime := by
  sorry

end OMA.S_oeis_a090291
