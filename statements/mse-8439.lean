import Mathlib

/-!
# cos A · cos 2A · cos 4A ⋯ cos 2ⁿ⁻¹A = sin 2ⁿA / (2ⁿ sin A)

The question: prove `cos A · cos 2A · cos 2²A ⋯ cos 2ⁿ⁻¹A = sin(2ⁿA) / (2ⁿ sin A)`. The right side needs `sin A ≠ 0`, which is assumed. Repeated use of `sin 2x = 2 sin x cos x` gives `2ⁿ sin A ∏_{k<n} cos(2ᵏA) = sin(2ⁿA)`.

Source: https://math.stackexchange.com/questions/8439
-/

namespace OMA.S_mse_8439

theorem main : ∀ (A : ℝ) (n : ℕ), Real.sin A ≠ 0 → ∏ k ∈ Finset.range n, Real.cos (2 ^ k * A) = Real.sin (2 ^ n * A) / (2 ^ n * Real.sin A) := by
  sorry

end OMA.S_mse_8439
