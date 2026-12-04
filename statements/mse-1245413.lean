import Mathlib

/-!
# If AB = 0 with A, B nonzero, neither A nor B is invertible

The question asks to show that if `AB = 0` for nonzero matrices `A` and `B`, then `A` and `B` are not invertible.
Formalized here for real `n × n` matrices.

Source: https://math.stackexchange.com/questions/1245413
-/

namespace OMA.S_mse_1245413

theorem main : ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ), A ≠ 0 → B ≠ 0 → A * B = 0 → ¬ IsUnit A ∧ ¬ IsUnit B := by
  sorry

end OMA.S_mse_1245413
