import Mathlib

/-!
# A² + I is invertible for every real symmetric matrix A

The question: show that the matrix `A² + I` is invertible for every `n × n` real symmetric matrix `A`. Formalized as `det(A² + I) ≠ 0`. If `(A² + I)v = 0` then `|Av|² + |v|² = 0`.

Source: https://math.stackexchange.com/questions/389100
-/

namespace OMA.S_mse_389100

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), A.transpose = A → (A ^ 2 + 1).det ≠ 0 := by
  sorry

end OMA.S_mse_389100
