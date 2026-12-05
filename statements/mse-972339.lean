import Mathlib

/-!
# An integer matrix with determinant ±1 has an integer inverse

The question: prove that if `A` is a square matrix with integer entries and `det A = ±1`, then `A⁻¹` has integer entries. Stated as: every entry of the inverse of `A` viewed over `ℚ` is an integer. Since `det A` is a unit of `ℤ`, `A` has an inverse `B` over `ℤ` (the adjugate times `det A⁻¹`), and the image of `B` in `ℚ` is the inverse of `A` there.

Source: https://math.stackexchange.com/questions/972339
-/

namespace OMA.S_mse_972339

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ), (A.det = 1 ∨ A.det = -1) → ∀ i j, ∃ z : ℤ, (A.map (Int.cast : ℤ → ℚ))⁻¹ i j = z := by
  sorry

end OMA.S_mse_972339
