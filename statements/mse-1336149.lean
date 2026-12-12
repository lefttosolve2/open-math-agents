import Mathlib

/-!
# If A² = A and A − I is invertible, then A = 0

The question: the matrix `A − I` is invertible and `A² = A`; show that `A = 0`. Stated for real `n × n` matrices. `A(A − I) = A² − A = 0`, and multiplying on the right by `(A − I)⁻¹` gives `A = 0`.

Source: https://math.stackexchange.com/questions/1336149
-/

namespace OMA.S_mse_1336149

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), A * A = A → IsUnit (A - 1) → A = 0 := by
  sorry

end OMA.S_mse_1336149
