import Mathlib

/-!
# Exponential of the identity matrix

The question asks for the matrix exponential of the n×n identity matrix.
Formalized here: for every n the exponential of the real n×n identity matrix equals e times the identity matrix.

Source: https://math.stackexchange.com/questions/700613
-/

namespace OMA.S_mse_700613

theorem main : ∀ n : ℕ, NormedSpace.exp (1 : Matrix (Fin n) (Fin n) ℝ) = Real.exp 1 • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  sorry

end OMA.S_mse_700613
