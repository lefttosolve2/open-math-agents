import Mathlib

/-!
# z³ + z̄ = 0 exactly when z = 0 or z⁴ = −1

The question: find the complex roots of `z³ + z̄ = 0`, and whether multiplying by `z` adds a root. Stated over `ℂ`: `z³ + z̄ = 0` if and only if `z = 0` or `z⁴ = −1`; so the roots are `0` and the four fourth roots of `−1`, and multiplying by `z` adds none. Multiplying by `z` gives `z⁴ = −|z|²`, so `|z|⁴ = |z|²` and `|z| = 1` when `z ≠ 0`; conversely `z⁴ = −1` gives `|z| = 1`, `z z̄ = 1` and `z(z³ + z̄) = z⁴ + 1 = 0`.

Source: https://math.stackexchange.com/questions/145102
-/

namespace OMA.S_mse_145102

theorem main : ∀ z : ℂ, z ^ 3 + starRingEnd ℂ z = 0 ↔ z = 0 ∨ z ^ 4 = -1 := by
  sorry

end OMA.S_mse_145102
