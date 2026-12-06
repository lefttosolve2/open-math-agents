import Mathlib

/-!
# If 1 = 2cosA cosB cosC + cosA cosB + cosB cosC + cosC cosA in a triangle, it is equilateral

The question: if in a triangle `ABC`, `1 = 2 cos A cos B cos C + cos A cos B + cos B cos C + cos C cos A`, prove the triangle is equilateral. Stated for positive reals `A, B, C` with `A + B + C = π`, concluding `A = B` and `B = C`. In a triangle `cos²A + cos²B + cos²C + 2 cos A cos B cos C = 1`, so the hypothesis gives `(cos A − cos B)² + (cos B − cos C)² + (cos C − cos A)² = 0`; the cosines are equal and cosine is injective on `[0, π]`.

Source: https://math.stackexchange.com/questions/1419328
-/

namespace OMA.S_mse_1419328

theorem main : ∀ A B C : ℝ, 0 < A → 0 < B → 0 < C → A + B + C = Real.pi → 1 = 2 * Real.cos A * Real.cos B * Real.cos C + Real.cos A * Real.cos B + Real.cos B * Real.cos C + Real.cos C * Real.cos A → A = B ∧ B = C := by
  sorry

end OMA.S_mse_1419328
