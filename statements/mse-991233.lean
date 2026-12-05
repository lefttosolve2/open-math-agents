import Mathlib

/-!
# If 3A⁹ − 7A⁴ + 4A = I, then A is invertible with inverse 3A⁸ − 7A³ + 4I

The question: `A` is a square matrix with `3A⁹ − 7A⁴ + 4A = I`; prove that `A` is invertible by finding `A⁻¹`. Stated for real `n × n` matrices: `B = 3A⁸ − 7A³ + 4I` satisfies `AB = BA = I`, since both products expand to `3A⁹ − 7A⁴ + 4A`.

Source: https://math.stackexchange.com/questions/991233
-/

namespace OMA.S_mse_991233

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), 3 * A ^ 9 - 7 * A ^ 4 + 4 * A = 1 → A * (3 * A ^ 8 - 7 * A ^ 3 + 4) = 1 ∧ (3 * A ^ 8 - 7 * A ^ 3 + 4) * A = 1 := by
  sorry

end OMA.S_mse_991233
