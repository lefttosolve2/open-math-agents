import Mathlib

/-!
# If A and B are mutual inverses then A^22 B^20 = A^2

The question asks for the value of `A^22 B^20` when `A` and `B` are mutual inverses.
Formalized here: for real `n × n` matrices with `A * B = 1` and `B * A = 1`, `A ^ 22 * B ^ 20 = A ^ 2`.

Source: https://math.stackexchange.com/questions/2220522
-/

namespace OMA.S_mse_2220522

theorem main : ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ), A * B = 1 → B * A = 1 → A ^ 22 * B ^ 20 = A ^ 2 := by
  sorry

end OMA.S_mse_2220522
