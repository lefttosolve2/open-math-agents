import Mathlib

/-!
# The reversal of a product of polynomials

The question asks about the product property for reversing the coefficients of polynomials.
Formalized here: `reverse (p * q) = reverse p * reverse q` for real polynomials.

Source: https://math.stackexchange.com/questions/640612
-/

namespace OMA.S_mse_640612

theorem main : ∀ p q : Polynomial ℝ, (p * q).reverse = p.reverse * q.reverse := by
  sorry

end OMA.S_mse_640612
