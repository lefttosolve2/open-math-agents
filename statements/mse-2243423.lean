import Mathlib

/-!
# If B² = I + BA and A² = AB, then A = 0

The question: if `B² = I + BA` and `A² = AB` for square matrices `A, B`, prove `A = 0`. Formalized over `ℝ`. `B(B − A) = I`, so `(B − A)B = I`; and `A(B − A) = AB − A² = 0`. Hence `A = A(B − A)B = 0`.

Source: https://math.stackexchange.com/questions/2243423
-/

namespace OMA.S_mse_2243423

theorem main : ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ), B ^ 2 = 1 + B * A → A ^ 2 = A * B → A = 0 := by
  sorry

end OMA.S_mse_2243423
