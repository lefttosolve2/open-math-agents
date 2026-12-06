import Mathlib

/-!
# If 12a + 6b + 4c + 3d = 0, then a + bx + cx² + dx³ has a root in (0, 1)

The question: if `12a + 6b + 4c + 3d = 0`, prove `a + bx + cx² + dx³ = 0` has a real solution in `(0, 1)`. The antiderivative `F(x) = ax + bx²/2 + cx³/3 + dx⁴/4` has `F(0) = 0 = (12a + 6b + 4c + 3d)/12 = F(1)`, so Rolle's theorem gives `F′(ξ) = 0` for some `ξ ∈ (0, 1)`.

Source: https://math.stackexchange.com/questions/2062860
-/

namespace OMA.S_mse_2062860

theorem main : ∀ a b c d : ℝ, 12 * a + 6 * b + 4 * c + 3 * d = 0 → ∃ x ∈ Set.Ioo (0 : ℝ) 1, a + b * x + c * x ^ 2 + d * x ^ 3 = 0 := by
  sorry

end OMA.S_mse_2062860
