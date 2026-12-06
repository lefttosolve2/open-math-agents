import Mathlib

/-!
# A + B + C = 0 makes det [[1, cos C, cos B], [cos C, 1, cos A], [cos B, cos A, 1]] vanish

The question: if `A + B + C = 0`, prove that the determinant with rows `(1, cos C, cos B)`, `(cos C, 1, cos A)`, `(cos B, cos A, 1)` is `0`. The determinant is `1 + 2 cos A cos B cos C − cos² A − cos² B − cos² C`; with `cos C = cos(A + B) = cos A cos B − sin A sin B` it reduces to `(1 − cos² A)(1 − cos² B) − sin² A sin² B = 0`.

Source: https://math.stackexchange.com/questions/2670286
-/

namespace OMA.S_mse_2670286

theorem main : ∀ A B C : ℝ, A + B + C = 0 → Matrix.det !![1, Real.cos C, Real.cos B; Real.cos C, 1, Real.cos A; Real.cos B, Real.cos A, 1] = 0 := by
  sorry

end OMA.S_mse_2670286
