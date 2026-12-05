import Mathlib

/-!
# A, B and A + B idempotent ⟹ AB = BA = 0

The question: suppose that `A, B` are idempotent matrices (`A² = A`) such that `A + B` is idempotent; prove that `AB = BA = 0`. Formalized for real `n × n` matrices. Expanding gives `AB + BA = 0`; multiplying by `A` on each side gives `AB = BA`, so `2AB = 0`.

Source: https://math.stackexchange.com/questions/287730
-/

namespace OMA.S_mse_287730

theorem main : ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ), A * A = A → B * B = B → (A + B) * (A + B) = A + B → A * B = 0 ∧ B * A = 0 := by
  sorry

end OMA.S_mse_287730
