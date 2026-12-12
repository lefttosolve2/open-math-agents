import Mathlib

/-!
# The exponential of a skew-symmetric real matrix is orthogonal

The question takes a real `n × n` matrix with `A = -Aᵀ` and asks to show that `e^A` is orthogonal.
Formalized here with the matrix exponential `NormedSpace.exp`: `(e^A)ᵀ e^A = 1` and `e^A (e^A)ᵀ = 1`.

Source: https://math.stackexchange.com/questions/672176
-/

namespace OMA.S_mse_672176

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), A.transpose = -A → (NormedSpace.exp A).transpose * NormedSpace.exp A = 1 ∧ NormedSpace.exp A * (NormedSpace.exp A).transpose = 1 := by
  sorry

end OMA.S_mse_672176
