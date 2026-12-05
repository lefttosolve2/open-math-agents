import Mathlib

/-!
# x^x ≥ √(2x^x - 1) for x ≥ 0

The question: for real `x ≥ 0`, show `x^x ≥ √(2x^x - 1)`. Here `x^x` is the real power (with `0^0 = 1`).

Source: https://math.stackexchange.com/questions/770981
-/

namespace OMA.S_mse_770981

theorem main : ∀ x : ℝ, 0 ≤ x → Real.sqrt (2 * x ^ x - 1) ≤ x ^ x := by
  sorry

end OMA.S_mse_770981
