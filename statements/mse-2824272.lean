import Mathlib

/-!
# x²y/(1 + x⁴ + y²) has no global minimum

The question: prove that `f(x, y) = x²y/(1 + x⁴ + y²)` has no global minimum on `ℝ²`. Since `x²y ≥ −(x⁴ + y²)/2`, every value is greater than `−1/2`; but `f(s, −s²) = −s⁴/(1 + 2s⁴)` comes as close to `−1/2` as we like, so it drops below any given value `m > −1/2`.

Source: https://math.stackexchange.com/questions/2824272
-/

namespace OMA.S_mse_2824272

theorem main : ¬ ∃ x₀ y₀ : ℝ, ∀ x y : ℝ, x₀ ^ 2 * y₀ / (1 + x₀ ^ 4 + y₀ ^ 2) ≤ x ^ 2 * y / (1 + x ^ 4 + y ^ 2) := by
  sorry

end OMA.S_mse_2824272
