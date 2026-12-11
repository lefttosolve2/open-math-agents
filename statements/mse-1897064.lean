import Mathlib

/-!
# If cos²A + cos²B + cos²C = 1 in a triangle, the triangle is right-angled

The question: if `A, B, C` are the angles of a triangle and `cos²A + cos²B + cos²C = 1`, prove that the triangle is right-angled. The angles are positive reals with `A + B + C = π`; the conclusion is that one of them equals `π/2`. Writing `cos C = −cos(A + B)` gives `cos²A + cos²B + cos²C = 1 − 2 cos A cos B cos C`, so one cosine is `0`, and on `(0, π)` that forces the angle to be `π/2`.

Source: https://math.stackexchange.com/questions/1897064
-/

namespace OMA.S_mse_1897064

theorem main : ∀ A B C : ℝ, 0 < A → 0 < B → 0 < C → A + B + C = Real.pi → Real.cos A ^ 2 + Real.cos B ^ 2 + Real.cos C ^ 2 = 1 → A = Real.pi / 2 ∨ B = Real.pi / 2 ∨ C = Real.pi / 2 := by
  sorry

end OMA.S_mse_1897064
