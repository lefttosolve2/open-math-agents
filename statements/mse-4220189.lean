import Mathlib

/-!
# Powers of a square matrix commute and follow the law of exponents

The question asks whether `A^n = A^(n-1) A = A^(n-2) A^2 = ... = A A^(n-1)` for a square matrix.
Formalized here: for a real `n × n` matrix `A` and natural numbers `k ≤ j`, `A ^ j = A ^ (j - k) * A ^ k` and `A ^ j = A ^ k * A ^ (j - k)`.

Source: https://math.stackexchange.com/questions/4220189
-/

namespace OMA.S_mse_4220189

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (k j : ℕ), k ≤ j → A ^ j = A ^ (j - k) * A ^ k ∧ A ^ j = A ^ k * A ^ (j - k) := by
  sorry

end OMA.S_mse_4220189
