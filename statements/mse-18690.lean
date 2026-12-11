import Mathlib

/-!
# The sum of the binomial coefficients C(n, i) is 2^n

The question asks for an algebraic proof that `∑_{i=0}^n C(n, i) = 2^n`.
Formalized here: that identity in the natural numbers.

Source: https://math.stackexchange.com/questions/18690
-/

namespace OMA.S_mse_18690

theorem main : ∀ n : ℕ, ∑ i ∈ Finset.range (n + 1), n.choose i = 2 ^ n := by
  sorry

end OMA.S_mse_18690
