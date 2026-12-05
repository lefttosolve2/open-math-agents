import Mathlib

/-!
# e^(-x²) < 1/x²

The question asks for an easy way to show `e^(-x²) < 1/x²`.
Formalized here: for real `x ≠ 0`.

Source: https://math.stackexchange.com/questions/2291656
-/

namespace OMA.S_mse_2291656

theorem main : ∀ x : ℝ, x ≠ 0 → Real.exp (-x ^ 2) < 1 / x ^ 2 := by
  sorry

end OMA.S_mse_2291656
