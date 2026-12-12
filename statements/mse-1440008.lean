import Mathlib

/-!
# (2i)ⁿ ≠ 1 for every positive integer n

The question: prove there is no positive integer `n` with `(2i)ⁿ = 1` (so `2i` is not a root of unity). Taking norms, `‖(2i)ⁿ‖ = 2ⁿ > 1 = ‖1‖`.

Source: https://math.stackexchange.com/questions/1440008
-/

namespace OMA.S_mse_1440008

theorem main : ∀ n : ℕ, 0 < n → (2 * Complex.I) ^ n ≠ 1 := by
  sorry

end OMA.S_mse_1440008
