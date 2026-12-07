import Mathlib

/-!
# A diagonalizable matrix with all eigenvalues ±1 is its own inverse

The question: let `A` be a diagonalizable matrix whose eigenvalues are all `1` or `−1`; show that `A⁻¹ = A`. Diagonalizable is written out as `A = PDP⁻¹` with `P` invertible and `D` diagonal; the diagonal entries of `D` are the eigenvalues of `A`, so each is `1` or `−1`. Then `D² = I`, so `A² = PD²P⁻¹ = I`, and `A⁻¹ = A`. Real square matrices of any size `n`.

Source: https://math.stackexchange.com/questions/2776627
-/

namespace OMA.S_mse_2776627

theorem main : ∀ (n : ℕ) (A P : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ), IsUnit P.det → (∀ i, d i = 1 ∨ d i = -1) → A = P * Matrix.diagonal d * P⁻¹ → A⁻¹ = A := by
  sorry

end OMA.S_mse_2776627
