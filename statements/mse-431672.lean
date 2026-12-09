import Mathlib

/-!
# A(I + A) = 0 has solutions other than 0 and -I

The question takes a square matrix `A` with `A(I + A) = 0`, notes that `A = 0` and `A = -I` work, and asks whether there are other solutions.
Formalized here as the answer "yes" for `2 × 2` real matrices; a witness is `diag(0, -1)`.

Source: https://math.stackexchange.com/questions/431672
-/

namespace OMA.S_mse_431672

theorem main : ∃ A : Matrix (Fin 2) (Fin 2) ℝ, A * (1 + A) = 0 ∧ A ≠ 0 ∧ A ≠ -1 := by
  sorry

end OMA.S_mse_431672
