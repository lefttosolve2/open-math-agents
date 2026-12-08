import Mathlib

/-!
# Every natural number is a sum of distinct elements of the primes together with 1

The question: with `Q` the set of primes together with `1`, is every positive integer a sum of distinct elements of `Q`? Yes. Stated for every natural `n` (`0` is the empty sum) with a finite set of distinct summands. Proof by strong induction, using Bertrand's postulate: for `n ≥ 2` take a prime `p` with `n/2 < p ≤ n`; the rest `n − p < p` is a sum of distinct elements of `Q` that are all at most `n − p`, so `p` is not among them.

Source: https://math.stackexchange.com/questions/1535354
-/

namespace OMA.S_mse_1535354

theorem main : ∀ n : ℕ, ∃ s : Finset ℕ, (∀ x ∈ s, x.Prime ∨ x = 1) ∧ ∑ x ∈ s, x = n := by
  sorry

end OMA.S_mse_1535354
