import Mathlib

/-!
# ∫ₓ¹ dt/(1 + t²) = ∫₁^{1/x} dt/(1 + t²) for x > 0

The question: prove `∫ₓ¹ 1/(1 + t²) dt = ∫₁^{1/x} 1/(1 + t²) dt` for `x > 0`. Both sides are differences of `arctan`, and `arctan(1/x) = π/2 − arctan x` for `x > 0`, with `arctan 1 = π/4`.

Source: https://math.stackexchange.com/questions/3753851
-/

namespace OMA.S_mse_3753851

theorem main : ∀ x : ℝ, 0 < x → ∫ t in x..1, 1 / (1 + t ^ 2) = ∫ t in (1 : ℝ)..(1 / x), 1 / (1 + t ^ 2) := by
  sorry

end OMA.S_mse_3753851
