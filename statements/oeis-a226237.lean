import Mathlib

/-!
# OEIS A226237: Sum of the parts in the Goldbach partitions of 2n

Source: https://oeis.org/A226237
Credit: @max-otc

The claim is Goldbach's Conjecture in the form stated on the OEIS page: a(n) > 0 for all n > 2.
Here a(n) is the sum of the parts over all partitions of 2n into two primes p ≤ q.
Offset 1, with n a natural number. The condition n > 2 is stated as 2 < n.
-/

namespace OMA.S_oeis_a226237

/-- a n is the sum of the parts p + (2n - p) over all primes p ≤ n with 2n - p prime. -/
def a (n : ℕ) : ℕ :=
  ∑ p ∈ (Finset.range (n + 1)).filter (fun p => p.Prime ∧ (2 * n - p).Prime),
    (p + (2 * n - p))

theorem main : ∀ n : ℕ, 2 < n → 0 < a n := by
  sorry

end OMA.S_oeis_a226237
