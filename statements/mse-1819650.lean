import Mathlib

/-!
# The sum of r^4 in terms of the sum of r^2

The question asks for a proof that `∑_{r=1}^n r⁴ = ((3n² + 3n - 1)/5) ∑_{r=1}^n r²`.
Formalized here: `5 ∑_{r=0}^n r⁴ = (3n² + 3n - 1) ∑_{r=0}^n r²` in the rationals.

Source: https://math.stackexchange.com/questions/1819650
-/

namespace OMA.S_mse_1819650

theorem main : ∀ n : ℕ, 5 * ∑ r ∈ Finset.range (n + 1), (r : ℚ) ^ 4 =
    (3 * (n : ℚ) ^ 2 + 3 * n - 1) * ∑ r ∈ Finset.range (n + 1), (r : ℚ) ^ 2 := by
  sorry

end OMA.S_mse_1819650
