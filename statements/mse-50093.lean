import Mathlib

/-!
# (1 + sin A − cos A)/(1 + sin A + cos A) = tan(A/2)

The question: prove `(1 + sin A − cos A)/(1 + sin A + cos A) = tan(A/2)`. Stated for real `A` with the denominator `1 + sin A + cos A` nonzero, the case in which the left side is defined. With `θ = A/2`, `1 + sin 2θ − cos 2θ = 2 sin θ (sin θ + cos θ)` and `1 + sin 2θ + cos 2θ = 2 cos θ (sin θ + cos θ)`.

Source: https://math.stackexchange.com/questions/50093
-/

namespace OMA.S_mse_50093

theorem main : ∀ A : ℝ, 1 + Real.sin A + Real.cos A ≠ 0 → (1 + Real.sin A - Real.cos A) / (1 + Real.sin A + Real.cos A) = Real.tan (A / 2) := by
  sorry

end OMA.S_mse_50093
