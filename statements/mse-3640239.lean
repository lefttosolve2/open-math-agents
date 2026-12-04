import Mathlib

/-!
# |(x − x₀)(x − x₁)| ≤ (x₁ − x₀)²/4 for x between x₀ and x₁

The question asks to prove `|(x − x₀)(x − x₁)| ≤ (1/4)(x₁ − x₀)²` for all `x` in the interval from `x₀` to `x₁`.
Formalized here for reals `x₀ ≤ x ≤ x₁`.

Source: https://math.stackexchange.com/questions/3640239
-/

namespace OMA.S_mse_3640239

theorem main : ∀ x x₀ x₁ : ℝ, x₀ ≤ x → x ≤ x₁ → |(x - x₀) * (x - x₁)| ≤ 1 / 4 * (x₁ - x₀) ^ 2 := by
  sorry

end OMA.S_mse_3640239
