import Mathlib

/-!
# The floor function ℝ → ℤ is onto but not one-to-one

The question: prove that the greatest integer function `ℝ → ℤ` is onto but not `1-1`. Every integer `n` is its own floor, and `⌊0⌋ = ⌊1/2⌋ = 0`.

Source: https://math.stackexchange.com/questions/568400
-/

namespace OMA.S_mse_568400

theorem main : Function.Surjective (Int.floor : ℝ → ℤ) ∧ ¬ Function.Injective (Int.floor : ℝ → ℤ) := by
  sorry

end OMA.S_mse_568400
