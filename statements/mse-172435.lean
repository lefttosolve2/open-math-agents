import Mathlib

/-!
# n² + n is even

The question asks: to prove by induction that `n² + n` is even.
Formalized here as the statement below.

Source: https://math.stackexchange.com/questions/172435
-/

namespace OMA.S_mse_172435

theorem main : ∀ n : ℕ, Even (n ^ 2 + n) := by
  sorry

end OMA.S_mse_172435
