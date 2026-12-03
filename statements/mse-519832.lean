import Mathlib

/-!
# Sum of binomial coefficients is 2^n

The question asks: to prove `C(n,0)+…+C(n,n) = 2^n`.
Formalized here as the statement below.

Source: https://math.stackexchange.com/questions/519832
-/

namespace OMA.S_mse_519832

theorem main : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), n.choose k = 2 ^ n := by
  sorry

end OMA.S_mse_519832
