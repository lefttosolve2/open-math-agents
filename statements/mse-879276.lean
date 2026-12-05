import Mathlib

/-!
# tr(AB) = tr(A)·tr(B) fails in general

The question: is `tr(AB) = tr(A)·tr(B)` true for all square matrices? Stated as its negation for real `2 × 2` matrices. With `A = B = I`, `tr(AB) = 2` while `tr(A)·tr(B) = 4`.

Source: https://math.stackexchange.com/questions/879276
-/

namespace OMA.S_mse_879276

theorem main : ¬ ∀ A B : Matrix (Fin 2) (Fin 2) ℝ, (A * B).trace = A.trace * B.trace := by
  sorry

end OMA.S_mse_879276
