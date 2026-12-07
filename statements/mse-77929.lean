import Mathlib

/-!
# det A = ½ · det [[tr A, 1], [tr A², tr A]] for every 2 × 2 matrix

The question: show that `det(A) = ½ |tr(A) 1; tr(A²) tr(A)|` for every `2 × 2` matrix. Stated for real `2 × 2` matrices. The `2 × 2` determinant on the right is `tr(A)² − tr(A²)`, and expanding both sides in the entries gives `2(ad − bc)`.

Source: https://math.stackexchange.com/questions/77929
-/

namespace OMA.S_mse_77929

theorem main : ∀ A : Matrix (Fin 2) (Fin 2) ℝ, A.det = 1 / 2 * Matrix.det !![A.trace, 1; (A ^ 2).trace, A.trace] := by
  sorry

end OMA.S_mse_77929
