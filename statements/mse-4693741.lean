import Mathlib

/-!
# sin²7θ − sin²4θ = sin 11θ sin 3θ

The question: prove `sin²7θ − sin²4θ = sin 11θ sin 3θ`. With `11θ = 7θ + 4θ` and `3θ = 7θ − 4θ`, `sin(a + b) sin(a − b) = sin²a cos²b − cos²a sin²b = sin²a − sin²b`.

Source: https://math.stackexchange.com/questions/4693741
-/

namespace OMA.S_mse_4693741

theorem main : ∀ θ : ℝ, Real.sin (7 * θ) ^ 2 - Real.sin (4 * θ) ^ 2 = Real.sin (11 * θ) * Real.sin (3 * θ) := by
  sorry

end OMA.S_mse_4693741
