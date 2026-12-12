import Mathlib

/-!
# The matrix [[2, 0], [−1, 2]] is not diagonalizable

The question: show that `A = [[2, 0], [−1, 2]]` is not diagonalizable. Real entries; diagonalizable means `A = P D P⁻¹` with `P` invertible and `D` diagonal. From `AP = PD`, each column `p` of `P` satisfies `2p₀ = d p₀` and `−p₀ + 2p₁ = d p₁`, which force `p₀ = 0`; then `det P = 0`.

Source: https://math.stackexchange.com/questions/2930173
-/

namespace OMA.S_mse_2930173

theorem main : ¬ ∃ (P : Matrix (Fin 2) (Fin 2) ℝ) (d : Fin 2 → ℝ), IsUnit P.det ∧ !![2, 0; -1, 2] = P * Matrix.diagonal d * P⁻¹ := by
  sorry

end OMA.S_mse_2930173
