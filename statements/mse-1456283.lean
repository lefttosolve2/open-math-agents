import Mathlib

/-!
# If AAᵀ = A then A³ = A

The question: prove that if `AAᵀ = A` then `A³ = A`, without assuming `A` invertible. Stated for real `n × n` matrices. Transposing, `Aᵀ = (AAᵀ)ᵀ = AAᵀ = A`, so `A² = A` and `A³ = A`.

Source: https://math.stackexchange.com/questions/1456283
-/

namespace OMA.S_mse_1456283

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), A * A.transpose = A → A ^ 3 = A := by
  sorry

end OMA.S_mse_1456283
