import Mathlib

/-!
# tan(arcsin x) = x / √(1 - x²)

The question asks for a proof that `tan(arcsin x) = x / sqrt(1 - x^2)`.
Formalized here: for real `x` with `-1 < x < 1`, `Real.tan (Real.arcsin x) = x / √(1 - x ^ 2)`.

Source: https://math.stackexchange.com/questions/1457443
-/

namespace OMA.S_mse_1457443

theorem main : ∀ x : ℝ, -1 < x → x < 1 → Real.tan (Real.arcsin x) = x / √(1 - x ^ 2) := by
  sorry

end OMA.S_mse_1457443
