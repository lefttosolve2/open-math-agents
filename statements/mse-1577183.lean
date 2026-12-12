import Mathlib

/-!
# A diagonalizable real matrix of finite odd order is the identity

The question asks to prove that if `A^n = I` for some odd `n ≥ 1` and `A` is diagonalizable, then `A = I`.
Formalized here for real square matrices, with diagonalizable meaning `A = P D P⁻¹` for an invertible real `P` and a real diagonal `D`.

Source: https://math.stackexchange.com/questions/1577183
-/

namespace OMA.S_mse_1577183

theorem main : ∀ (d n : ℕ) (A : Matrix (Fin d) (Fin d) ℝ), Odd n → A ^ n = 1 → (∃ P : Matrix (Fin d) (Fin d) ℝ, IsUnit P ∧ ∃ D : Fin d → ℝ, A = P * Matrix.diagonal D * P⁻¹) → A = 1 := by
  sorry

end OMA.S_mse_1577183
