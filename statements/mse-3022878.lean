import Mathlib

/-!
# If tan α = 2, then (sin³α − 2cos³α + 3cos α)/(3 sin α + 2 cos α) = 21/40

The question: given `tan α = 2`, evaluate `(sin³α − 2cos³α + 3cos α)/(3 sin α + 2 cos α)`. The value is `21/40` for every real `α` with `tan α = 2`. From `tan α = 2`, `cos α ≠ 0` and `sin α = 2 cos α`, so `cos²α = 1/5`; the numerator is `6cos³α + 3cos α = (21/5) cos α` and the denominator is `8 cos α`.

Source: https://math.stackexchange.com/questions/3022878
-/

namespace OMA.S_mse_3022878

theorem main : ∀ α : ℝ, Real.tan α = 2 → (Real.sin α ^ 3 - 2 * Real.cos α ^ 3 + 3 * Real.cos α) / (3 * Real.sin α + 2 * Real.cos α) = 21 / 40 := by
  sorry

end OMA.S_mse_3022878
