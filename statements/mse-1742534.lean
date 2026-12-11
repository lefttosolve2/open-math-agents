import Mathlib

/-!
# The sum of the binomial coefficients C(n,i) is 2^n

The question asks for a proof by induction that `∑_{i=0}^n C(n,i) = 2^n`.
Formalized here: that identity for every natural `n`.

Source: https://math.stackexchange.com/questions/1742534
-/

namespace OMA.S_mse_1742534

theorem main : ∀ n : ℕ, ∑ i ∈ Finset.range (n + 1), n.choose i = 2 ^ n := by
  sorry

end OMA.S_mse_1742534
