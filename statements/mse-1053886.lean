import Mathlib

/-!
# A 2 x 2 real matrix with A^3 = 0 has A^2 = 0

The question asks: given a `2 × 2` matrix `A` with `A^3 = 0`, show that `A^2 = 0`.
Formalized here for real `2 × 2` matrices.

Source: https://math.stackexchange.com/questions/1053886
-/

namespace OMA.S_mse_1053886

theorem main : ∀ A : Matrix (Fin 2) (Fin 2) ℝ, A ^ 3 = 0 → A ^ 2 = 0 := by
  sorry

end OMA.S_mse_1053886
