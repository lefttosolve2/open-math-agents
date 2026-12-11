import Mathlib

/-!
# If S is diagonalizable and S + 5T = I, then T is diagonalizable

The question: `S` is diagonalizable and `S + 5T = I`; prove `T` is diagonalizable. Stated for real `n × n` matrices: if `P` is invertible and `P⁻¹SP` is diagonal, then `P⁻¹TP` is diagonal too. `T = (I − S)/5`, so `P⁻¹TP = (I − P⁻¹SP)/5`.

Source: https://math.stackexchange.com/questions/1858092
-/

namespace OMA.S_mse_1858092

theorem main : ∀ (n : ℕ) (S T P : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ), IsUnit P.det → P⁻¹ * S * P = Matrix.diagonal d → S + (5 : ℝ) • T = 1 → ∃ e : Fin n → ℝ, P⁻¹ * T * P = Matrix.diagonal e := by
  sorry

end OMA.S_mse_1858092
