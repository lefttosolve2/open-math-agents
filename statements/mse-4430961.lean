import Mathlib

/-!
# ‖a + b‖² − γ‖a‖² = (1 − γ)‖a + b/(1 − γ)‖² − (γ/(1 − γ))‖b‖²

The question: for vectors `a, b ∈ ℝⁿ` and `γ ∈ [0, 1)`, prove `‖a + b‖₂² − γ‖a‖₂² = (1 − γ)‖a + b/(1 − γ)‖₂² − (γ/(1 − γ))‖b‖₂²`. Expanding both squared norms with the inner product, the right side becomes `(1 − γ)‖a‖² + 2⟨a, b⟩ + ‖b‖²`.

Source: https://math.stackexchange.com/questions/4430961
-/

namespace OMA.S_mse_4430961

theorem main : ∀ (n : ℕ) (a b : EuclideanSpace ℝ (Fin n)) (γ : ℝ), 0 ≤ γ → γ < 1 → ‖a + b‖ ^ 2 - γ * ‖a‖ ^ 2 = (1 - γ) * ‖a + (1 / (1 - γ)) • b‖ ^ 2 - γ / (1 - γ) * ‖b‖ ^ 2 := by
  sorry

end OMA.S_mse_4430961
