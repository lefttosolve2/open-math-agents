import Mathlib

/-!
# A square matrix with a zero row or column is not invertible

A square matrix with at least one zero row or at least one zero column is not invertible.

Source: https://math.stackexchange.com/questions/523299
-/

namespace OMA.S_mse_523299

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), ((∃ i, ∀ j, A i j = 0) ∨ (∃ j, ∀ i, A i j = 0)) →
    ¬ IsUnit A := by
  sorry

end OMA.S_mse_523299
