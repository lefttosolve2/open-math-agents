import Mathlib

/-!
# If A, B, A + I and A + B are idempotent, then AB = BA

The question: if `A`, `B`, `A + I`, `A + B` are idempotent matrices, show `AB = BA`. Stated for real `n × n` matrices. `(A + I)² = A² + 2A + I = 3A + I`, so `A + I` idempotent forces `2A = 0`, hence `A = 0`, and then `AB = 0 = BA`.

Source: https://math.stackexchange.com/questions/1605229
-/

namespace OMA.S_mse_1605229

theorem main : ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ), A * A = A → B * B = B → (A + 1) * (A + 1) = A + 1 → (A + B) * (A + B) = A + B → A * B = B * A := by
  sorry

end OMA.S_mse_1605229
