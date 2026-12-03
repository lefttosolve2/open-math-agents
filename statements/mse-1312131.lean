import Mathlib

/-!
# A 3x3 real matrix with A^2 ≠ I and A^4 = I

The question asks for a real `3 × 3` matrix `A` with `A^2 ≠ I` and `A^4 = I`.
Formalized here: such a matrix exists (a quarter turn in one plane, identity on the third axis).

Source: https://math.stackexchange.com/questions/1312131
-/

namespace OMA.S_mse_1312131

theorem main : ∃ A : Matrix (Fin 3) (Fin 3) ℝ, A ^ 2 ≠ 1 ∧ A ^ 4 = 1 := by
  sorry

end OMA.S_mse_1312131
