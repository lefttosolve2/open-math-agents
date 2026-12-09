import Mathlib

/-!
# x⁴ + a₁x³ + a₂x² + a₃x + a₄ with a₄ < 0 has at least two real roots

The question: if `a₄ < 0`, show `x⁴ + a₁x³ + a₂x² + a₃x + a₄ = 0` has at least two real solutions. The value at `0` is `a₄ < 0`, and with `R = 1 + |a₁| + |a₂| + |a₃| + |a₄|` the value at `±R` is at least `R³ > 0`. The intermediate value theorem gives a root in `(−R, 0)` and one in `(0, R)`.

Source: https://math.stackexchange.com/questions/3618539
-/

namespace OMA.S_mse_3618539

theorem main : ∀ a₁ a₂ a₃ a₄ : ℝ, a₄ < 0 → ∃ x y : ℝ, x ≠ y ∧ x ^ 4 + a₁ * x ^ 3 + a₂ * x ^ 2 + a₃ * x + a₄ = 0 ∧ y ^ 4 + a₁ * y ^ 3 + a₂ * y ^ 2 + a₃ * y + a₄ = 0 := by
  sorry

end OMA.S_mse_3618539
