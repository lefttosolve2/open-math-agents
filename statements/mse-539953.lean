import Mathlib

/-!
# cos⁶x + 3 cos²x sin²x + sin⁶x = 1

The question: prove `cos⁶ x + 3 cos² x sin² x + sin⁶ x = 1`. With `u = sin² x + cos² x = 1`, the left side is `u³ − 3 cos² x sin² x (u − 1) = 1`.

Source: https://math.stackexchange.com/questions/539953
-/

namespace OMA.S_mse_539953

theorem main : ∀ x : ℝ, Real.cos x ^ 6 + 3 * Real.cos x ^ 2 * Real.sin x ^ 2 + Real.sin x ^ 6 = 1 := by
  sorry

end OMA.S_mse_539953
