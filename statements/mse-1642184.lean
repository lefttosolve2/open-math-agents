import Mathlib

/-!
# 16cos⁵A − 20cos³A + 5cos A = cos 5A

The question: prove `16cos⁵A − 20cos³A + 5cos A = cos 5A`. `cos 5A + cos 3A = 2 cos 4A cos A`, with `cos 4A = 2(2cos²A − 1)² − 1` and `cos 3A = 4cos³A − 3cos A`.

Source: https://math.stackexchange.com/questions/1642184
-/

namespace OMA.S_mse_1642184

theorem main : ∀ x : ℝ, 16 * Real.cos x ^ 5 - 20 * Real.cos x ^ 3 + 5 * Real.cos x = Real.cos (5 * x) := by
  sorry

end OMA.S_mse_1642184
