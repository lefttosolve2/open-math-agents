import Mathlib

/-!
# x⁴ + y⁴ − 4b²xy ≥ −2b⁴ for all real x, y

The question asks to prove that `x⁴ + y⁴ − 4b²xy ≥ −2b⁴` for all `x, y ∈ ℝ`.
Formalized here for every real `b` as well.

Source: https://math.stackexchange.com/questions/2947324
-/

namespace OMA.S_mse_2947324

theorem main : ∀ x y b : ℝ, x ^ 4 + y ^ 4 - 4 * b ^ 2 * x * y ≥ -2 * b ^ 4 := by
  sorry

end OMA.S_mse_2947324
