import Mathlib

/-!
# The sum of i/2^i is at most 2

The question asks for an induction proof that `∑_{i=1}^n i/2^i ≤ 2` for `n ≥ 1`.
Formalized here: for every `n`, `∑_{i=0}^{n-1} (i+1)/2^(i+1) ≤ 2` in the rationals.

Source: https://math.stackexchange.com/questions/527549
-/

namespace OMA.S_mse_527549

theorem main : ∀ n : ℕ, ∑ i ∈ Finset.range n, ((i : ℚ) + 1) / 2 ^ (i + 1) ≤ 2 := by
  sorry

end OMA.S_mse_527549
