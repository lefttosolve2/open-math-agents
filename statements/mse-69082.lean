import Mathlib

/-!
# If AB = A + B then AB = BA

The question asks for a proof that for matrices `A, B` with `AB = A + B`, `AB = BA`.
Formalized here: for `n × n` real matrices with `A * B = A + B`, `A * B = B * A`.

Source: https://math.stackexchange.com/questions/69082
-/

namespace OMA.S_mse_69082

theorem main : ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ), A * B = A + B → A * B = B * A := by
  sorry

end OMA.S_mse_69082
