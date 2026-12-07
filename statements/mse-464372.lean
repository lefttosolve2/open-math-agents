import Mathlib

/-!
# If every vector orthogonal to x is orthogonal to y, then y is a multiple of x

The question: `x, y ∈ ℝⁿ` are nonzero and every `z` orthogonal to `x` is orthogonal to `y`; prove `x` and `y` are collinear. Orthogonality is the dot product. Put `c = (y·x)/(x·x)` and `z = y − cx`; then `z·x = 0`, so `z·y = 0`, so `z·z = z·y − c(z·x) = 0` and `z = 0`.

Source: https://math.stackexchange.com/questions/464372
-/

namespace OMA.S_mse_464372

theorem main : ∀ (n : ℕ) (x y : Fin n → ℝ), x ≠ 0 → y ≠ 0 → (∀ z : Fin n → ℝ, z ⬝ᵥ x = 0 → z ⬝ᵥ y = 0) → ∃ c : ℝ, y = c • x := by
  sorry

end OMA.S_mse_464372
