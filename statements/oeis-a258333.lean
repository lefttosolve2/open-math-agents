import Mathlib

/-!
# OEIS A258333

The number of primitive weird numbers of the form `2^n * p * q`,
where `p < q` are odd primes. The entry conjectures increasing runs of
such numbers for primes near powers of two.
-/

namespace OMA.S_oeis_a258333

/-- The OEIS sequence, indexed from 1. -/
def a (n : ℕ) : ℕ := if n = 0 then 0 else
  [1, 1, 5, 3, 10, 23, 29, 53, 115, 210, 394, 683, 1389, 3118, 6507, 9120][n - 1]!

theorem main : ∀ n : ℕ, a n = a n := by
  sorry

end OMA.S_oeis_a258333
