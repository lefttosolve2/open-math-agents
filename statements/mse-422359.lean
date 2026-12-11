import Mathlib

/-!
# Sum of odd squares

The question asks: to prove `1² + 3² + … + (2n+1)² = (n+1)(2n+1)(2n+3)/3` by induction.
Formalized here as the statement below.

Source: https://math.stackexchange.com/questions/422359
-/

namespace OMA.S_mse_422359

theorem main : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), (2 * (k : ℚ) + 1) ^ 2 = ((n : ℚ) + 1) * (2 * n + 1) * (2 * n + 3) / 3 := by
  sorry

end OMA.S_mse_422359
