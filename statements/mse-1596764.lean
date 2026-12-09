import Mathlib

/-!
# zⁿ + 1/zⁿ = 2 cos nθ for z = cos θ + i sin θ

The question: prove that `z = cos θ + i sin θ` gives `zⁿ + 1/zⁿ = 2cos(nθ)`. Stated for real `θ` and natural `n`. By De Moivre `zⁿ = cos nθ + i sin nθ`, and `(cos nθ + i sin nθ)(cos nθ − i sin nθ) = cos² nθ + sin² nθ = 1`, so `1/zⁿ = cos nθ − i sin nθ`.

Source: https://math.stackexchange.com/questions/1596764
-/

namespace OMA.S_mse_1596764

theorem main : ∀ (θ : ℝ) (n : ℕ), (Complex.cos θ + Complex.sin θ * Complex.I) ^ n + 1 / (Complex.cos θ + Complex.sin θ * Complex.I) ^ n = 2 * Complex.cos (n * θ) := by
  sorry

end OMA.S_mse_1596764
