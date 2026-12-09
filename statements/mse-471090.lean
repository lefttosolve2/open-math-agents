import Mathlib

/-!
# If α, β are the roots of x² + 8x − 5 = 0, then α/β and β/α are the roots of 5x² + 74x + 5 = 0

The question: if `α` and `β` are the roots of `x² + 8x − 5 = 0`, find the quadratic equation whose roots are `α/β` and `β/α`. Stated with `α ≠ β` (the quadratic has discriminant `84 > 0`, so its two roots are distinct): `5(x − α/β)(x − β/α) = 5x² + 74x + 5` for every `x`, so the equation is `5x² + 74x + 5 = 0`. Here `α + β = −8`, `αβ = −5`, `α/β + β/α = ((α + β)² − 2αβ)/(αβ) = −74/5` and `(α/β)(β/α) = 1`.

Source: https://math.stackexchange.com/questions/471090
-/

namespace OMA.S_mse_471090

theorem main : ∀ α β : ℝ, α ≠ β → α ^ 2 + 8 * α - 5 = 0 → β ^ 2 + 8 * β - 5 = 0 → ∀ x : ℝ, 5 * ((x - α / β) * (x - β / α)) = 5 * x ^ 2 + 74 * x + 5 := by
  sorry

end OMA.S_mse_471090
