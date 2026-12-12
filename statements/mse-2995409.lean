import Mathlib

/-!
# If a < 1/a < b < 1/b then a < −1

The question asks: suppose that `a` and `b` are nonzero real numbers; prove that if `a < 1/a < b < 1/b` then `a < −1`.

Source: https://math.stackexchange.com/questions/2995409
-/

namespace OMA.S_mse_2995409

theorem main : ∀ a b : ℝ, a ≠ 0 → b ≠ 0 → a < 1 / a → 1 / a < b → b < 1 / b → a < -1 := by
  sorry

end OMA.S_mse_2995409
