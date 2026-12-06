import Mathlib

/-!
# If x³ = x for every x in a ring R, then 6x = 0

The question: `R` is a ring with `x³ = x` for all `x ∈ R`; prove `6x = 0` for all `x`. Applying the hypothesis to `2x` gives `8x = 8x³ = (2x)³ = 2x`, so `6x = 0`.

Source: https://math.stackexchange.com/questions/2061926
-/

namespace OMA.S_mse_2061926

theorem main : ∀ (R : Type) [Ring R], (∀ x : R, x ^ 3 = x) → ∀ x : R, 6 * x = 0 := by
  sorry

end OMA.S_mse_2061926
