import Mathlib

/-!
# If a₁ + a₂ sin x + a₃ cos x + a₄ sin 2x + a₅ cos 2x = 0 for all x, all aᵢ = 0

The question: if `a₁ + a₂ sin x + a₃ cos x + a₄ sin 2x + a₅ cos 2x = 0` is an identity in `x`, prove all `aᵢ = 0`. Stated for real coefficients and all real `x`. Evaluating at `x = 0, π` gives `a₃ = 0` and `a₁ + a₅ = 0`; at `x = ±π/2` gives `a₂ = 0` and `a₁ = a₅`; at `x = π/4` then gives `a₄ = 0`.

Source: https://math.stackexchange.com/questions/1402813
-/

namespace OMA.S_mse_1402813

theorem main : ∀ a1 a2 a3 a4 a5 : ℝ, (∀ x : ℝ, a1 + a2 * Real.sin x + a3 * Real.cos x + a4 * Real.sin (2 * x) + a5 * Real.cos (2 * x) = 0) → a1 = 0 ∧ a2 = 0 ∧ a3 = 0 ∧ a4 = 0 ∧ a5 = 0 := by
  sorry

end OMA.S_mse_1402813
