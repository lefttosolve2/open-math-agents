import Mathlib

/-!
# x + 3ˣ = 4 only for x = 1

The question: prove that `x = 1` for `x + 3ˣ = 4`. Stated over the reals as `x + 3ˣ = 4 ↔ x = 1`. The left side is strictly increasing in `x`: for `x < 1`, `3ˣ < 3`, and for `x > 1`, `3ˣ > 3`.

Source: https://math.stackexchange.com/questions/2540638
-/

namespace OMA.S_mse_2540638

theorem main : ∀ x : ℝ, x + (3 : ℝ) ^ x = 4 ↔ x = 1 := by
  sorry

end OMA.S_mse_2540638
