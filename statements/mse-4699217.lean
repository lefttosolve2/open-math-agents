import Mathlib

/-!
# A 3x3 matrix with two equal rows has no inverse

The question asks why a `3 × 3` matrix with two equal rows has no inverse.
Formalized here: for a real `3 × 3` matrix `A` with rows `i ≠ j` equal, `A` is not a unit.

Source: https://math.stackexchange.com/questions/4699217
-/

namespace OMA.S_mse_4699217

theorem main : ∀ (A : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3), i ≠ j → A i = A j → ¬ IsUnit A := by
  sorry

end OMA.S_mse_4699217
