import Mathlib

/-!
# A056636: conjectured largest even integer that is a sum of two primes
in at most n ways

Source: https://oeis.org/A056636
Credit: @gaudinfrederic

Conjecture (verbatim in the entry): "The Goldbach conjecture is that
every even number >= 4 is the sum of two primes."

`main` states that verbatim conjecture. The additional implicit claim
of the sequence definition - that the listed record values are the true
largest such integers - is a separate assertion and is not formalized.

## Encoding

* `Even n ∧ 4 ≤ n` for "even number ≥ 4"; `p + q = n` with
  `Nat.Prime p ∧ Nat.Prime q`; the order of `p`, `q` is irrelevant.
-/

namespace OMA.S_oeis_a056636

/-- The Goldbach conjecture: every even `n ≥ 4` is a sum of two
primes. -/
theorem main :
    ∀ n : ℕ, Even n → 4 ≤ n →
      ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n := by
  sorry

end OMA.S_oeis_a056636
