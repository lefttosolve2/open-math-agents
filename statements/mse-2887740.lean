import Mathlib

/-!
# (1 + 2 sin θ cos θ)/(cos²θ − sin²θ) = (1 + tan θ)/(1 − tan θ)

The question: prove that `(1 + 2 sin θ cos θ)/(cos²θ − sin²θ) = (1 + tan θ)/(1 − tan θ)`. The identity is stated where both sides are defined: `cos θ ≠ 0` and `cos²θ ≠ sin²θ`. With `1 = sin²θ + cos²θ` the left side is `(cos θ + sin θ)²/((cos θ − sin θ)(cos θ + sin θ))`, and the right side is `(cos θ + sin θ)/(cos θ − sin θ)`.

Source: https://math.stackexchange.com/questions/2887740
-/

namespace OMA.S_mse_2887740

theorem main : ∀ θ : ℝ, Real.cos θ ≠ 0 → Real.cos θ ^ 2 - Real.sin θ ^ 2 ≠ 0 → (1 + 2 * Real.sin θ * Real.cos θ) / (Real.cos θ ^ 2 - Real.sin θ ^ 2) = (1 + Real.tan θ) / (1 - Real.tan θ) := by
  sorry

end OMA.S_mse_2887740
