import Mathlib

/-!
# The sum of squared binomial coefficients equals the central binomial coefficient

The question asks for a combinatorial proof of `∑_{k=0}^n C(n,k)^2 = C(2n,n)`.
Formalized here: that identity in the natural numbers.

Source: https://math.stackexchange.com/questions/148583
-/

namespace OMA.S_mse_148583

theorem main : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), (n.choose k) ^ 2 = (2 * n).choose n := by
  sorry

end OMA.S_mse_148583
