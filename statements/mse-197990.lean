import Mathlib

/-!
# A 3×3 determinant equals (1 + a² + b²)³

The question: show that the determinant of `[[1 + a² − b², 2ab, −2b], [2ab, 1 − a² + b², 2a], [2b, −2a, 1 − a² − b²]]` equals `(1 + a² + b²)³`.

Source: https://math.stackexchange.com/questions/197990
-/

namespace OMA.S_mse_197990

theorem main : ∀ a b : ℝ, Matrix.det (!![1 + a ^ 2 - b ^ 2, 2 * a * b, -2 * b; 2 * a * b, 1 - a ^ 2 + b ^ 2, 2 * a; 2 * b, -2 * a, 1 - a ^ 2 - b ^ 2] : Matrix (Fin 3) (Fin 3) ℝ) = (1 + a ^ 2 + b ^ 2) ^ 3 := by
  sorry

end OMA.S_mse_197990
